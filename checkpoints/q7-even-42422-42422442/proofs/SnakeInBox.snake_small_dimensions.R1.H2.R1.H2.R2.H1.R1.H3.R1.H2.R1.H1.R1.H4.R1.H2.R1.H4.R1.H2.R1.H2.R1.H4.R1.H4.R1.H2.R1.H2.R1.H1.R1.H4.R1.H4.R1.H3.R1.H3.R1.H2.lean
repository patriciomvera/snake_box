import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s40778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798732086116386390102) (lf 9076545756577952743432) (lf 57349)) (node (lf 6510092313) (lf 3539327) (lf 936856483223175236) (lf 6510092313)) (node (lf 1564843) (lf 7822338305145354944536) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 9372081002112122585152) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13356032135) (lf 1148555359906676926) (lf 828739303156154380) (lf 13356032135)) (node (lf 15637749927) (lf 819747495654899752) (lf 15637749927) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 7822284264148849655836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 1130512367516958732) (lf 15101321431) (lf 15101321431))) (node (node (lf 663561) (lf 3408175) (lf 828743703887020052) (lf 663561)) (node (lf 1433773) (lf 954868679756505152) (lf 1433773) (lf 1433773)) (node (lf 1044949476249731208) (lf 7527055302971760164908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986815079) (lf 1130538757541249062) (lf 7986815079) (lf 7986815079))) (node (node (lf 14429642899) (lf 3490135) (lf 1062939679261392932) (lf 14429642899)) (node (lf 135802102669479) (lf 7379400274593406222360) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 7379517383576880857140) (lf 14027432137) (lf 14027432137)) (node (lf 16980484269) (lf 1130538762238869612) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1597575) (lf 140204310323383) (lf 882780302345797640) (lf 1597575)) (node (lf 99517413531813) (lf 900809545872900120) (lf 1098987168514900038) (lf 99517413531813)) (node (lf 8389107741) (lf 6641584557038233780252) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 9371900864724097204300) (lf 761883) (lf 761883))) (node (node (lf 110512261243017) (lf 3449251) (lf 8560226075896518934540) (lf 110512261243017)) (node (lf 3154485291) (lf 810742495423397932) (lf 3154485291) (lf 3154485291)) (node (lf 5839069255) (lf 7896161312436369653788) (lf 5839069255) (lf 5839069255)) (node (lf 15101313244) (lf 1130517865209397262) (lf 15101313244) (lf 15101313244))) (node (node (lf 46731190542357) (lf 3522871) (lf 7674584207470803320854) (lf 46731190542357)) (node (lf 16308953267) (lf 918844288233209928) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 8265006130714777223212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 107758045659163) (lf 16577781959) (lf 16577781959))) (node (node (lf 1677893641) (lf 3440993) (lf 828753599491670054) (lf 1677893641)) (node (lf 35737953558569) (lf 9371702677753190219800) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135158293) (lf 9298122882434240004148) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718383) (lf 630578720528236552) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 4630683653) (lf 1007731) (lf 1071931485487562760) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1144021517937393688) (lf 1062977062656868440) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 8264916049926136627228) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 138002668584987) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3277077) (lf 6789077437138304417806) (lf 1155085)) (node (lf 11068532865973856010252) (lf 1008901984982138926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852103) (lf 8264925063722461151272) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 1130533258775068692) (lf 1925351) (lf 1925351))) (node (node (lf 99516339658901) (lf 3227973) (lf 9076861016248450646038) (lf 99516339658901)) (node (lf 101716973740197) (lf 1008918473160097859) (lf 101716973740197) (lf 101716973740197)) (node (lf 121509793800333) (lf 9298167914032467279916) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 1130537660177088582) (lf 15638241481) (lf 15638241481))) (node (node (lf 101165338640532) (lf 3244397) (lf 1044926381605847078) (lf 101165338640532)) (node (lf 106115288719513) (lf 7527055291976643887128) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 9371846809433940754486) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 7305577260705321746440) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764803079) (lf 1139548160517701820) (lf 8559955859918876213260) (lf 4764803079)) (node (lf 22542605918217) (lf 918823944650850332) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575609) (lf 7527082315773431414812) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013))) (node (node (lf 918828892453707914) (lf 3162407) (lf 882783598196326414) (lf 918828892453707914)) (node (lf 11142328850567594852390) (lf 864791188510081078) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99135164195684672269221896) (lf 7896107275837910876200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 1130538756467507222) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832446984211) (lf 3359055) (lf 828752499980042276) (lf 47832446984211)) (node (lf 1499191) (lf 1144031961552699459) (lf 1499191) (lf 1499191)) (node (lf 12322920488879407054918) (lf 9298023799943902789678) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792478765) (lf 134148203937819) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 120958896808076) (lf 3449251) (lf 936849886153408568) (lf 120958896808076)) (node (lf 499739) (lf 8264961083723387158552) (lf 499739) (lf 499739)) (node (lf 103367511405016791359471638) (lf 9298059838636526469184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664576181) (lf 7674584199774221926408) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 548871) (lf 16577880279) (lf 7674674271766769500168) (lf 548871)) (node (lf 319523) (lf 878287699444989976) (lf 107760730177604) (lf 319523)) (node (lf 2056363) (lf 9371864807339775852568) (lf 2056363) (lf 2056363)) (node (lf 48934106505241) (lf 9371864833728054919240) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 40134925950981) (lf 70927023611969) (lf 7674728317161321299980) (lf 40134925950981)) (node (lf 12416524453) (lf 918826693899681832) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 9371810766343270563868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827031) (lf 1130531059214909452) (lf 1827031) (lf 1827031))) (node (node (lf 82814444134824463330082835) (lf 3522863) (lf 8560172037099036901396) (lf 82814444134824463330082835)) (node (lf 12953428137) (lf 963877535526600768) (lf 12953428137) (lf 12953428137)) (node (lf 614411) (lf 7822230229749414133804) (lf 614411) (lf 614411)) (node (lf 7449927751) (lf 1130512370469748792) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026202252887867526) (lf 3277145) (lf 9003056033251550101540) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 8264843990133075312664) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 138004682244206) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1335443) (lf 16577896633) (lf 8707754990291166740488) (lf 1335443)) (node (lf 99517413499013) (lf 918817891968114712) (lf 1044943973791891526) (lf 99517413499013)) (node (lf 16980123837) (lf 7895963154052764991516) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 9372081008709192351820) (lf 680011) (lf 680011))) (node (node (lf 7379454317793297612932) (lf 3178761) (lf 1044912086343942156) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 954857684640227372) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 8265105201110486532124) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877))) (node (node (lf 46732801187861) (lf 3359035) (lf 828744803398647830) (lf 46732801187861)) (node (lf 31339638579221) (lf 963880282359513160) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114897932) (lf 8265042159511796252716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841))) (node (node (lf 48929945329673) (lf 3539297) (lf 891803991590617126) (lf 48929945329673)) (node (lf 35737953542169) (lf 7084324427007554584600) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610133) (lf 7379562420672666271798) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040927441) (lf 6051171642093026263048) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 11074084997) (lf 2056427) (lf 9003056017858387312648) (lf 11074084997)) (node (lf 100616656707719) (lf 783715955829489692) (lf 130850474541144) (lf 100616656707719)) (node (lf 1581247) (lf 6715398554930970476572) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 1130485978969063432) (lf 6510321749) (lf 6510321749))) (node (node (lf 5167620109) (lf 3326231) (lf 6789140487533087719438) (lf 5167620109)) (node (lf 12684992677) (lf 864790095440904244) (lf 12684992677) (lf 12684992677)) (node (lf 48933166964745) (lf 8264952085320225423400) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 137998642446356) (lf 1990891) (lf 1990891))) (node (node (lf 117110136316053) (lf 3162439) (lf 7674593222366639472676) (lf 117110136316053)) (node (lf 103916265447573) (lf 963886874261880899) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117504253868195217548) (lf 7527082325669036064814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638012073) (lf 114355115524123) (lf 15638012073) (lf 15638012073))) (node (node (lf 237595) (lf 3482023) (lf 882806687940509752) (lf 237595)) (node (lf 12416639129) (lf 9297942723055982067736) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 9371864823832450269238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617434119) (lf 70927023726655) (lf 7231862344203410636812) (lf 2617434119)) (node (lf 57727112241161) (lf 963856087936163868) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 9297969746852769595420) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 1130481581190922252) (lf 14832803997) (lf 14832803997))) (node (node (lf 385039) (lf 3326247) (lf 1044913185855569934) (lf 385039)) (node (lf 11745452199) (lf 963870381587324982) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035271) (lf 7822338313941447966760) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 90168543707163) (lf 6778560549) (lf 6778560549))) (node (node (lf 84023517546404981246148614) (lf 3490127) (lf 7674737337554715590692) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 1144037461594194016) (lf 65424767508503) (lf 65424767508503)) (node (lf 12322920488879407022094) (lf 9298059828740921819182) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13429788191944845590604) (lf 8590655515) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12751913102) (lf 3391869) (lf 1044936277210497080) (lf 12751913102)) (node (lf 516123) (lf 7527136356769936703512) (lf 516123) (lf 516123)) (node (lf 118211661586583) (lf 8265060184905422045248) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 8781388844198808289288) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1106053) (lf 17114783927) (lf 828737106817253384) (lf 1106053)) (node (lf 1368227) (lf 783709902542848024) (lf 936857580050448454) (lf 1368227)) (node (lf 4362575917) (lf 8265105198911463276568) (lf 4362575917) (lf 4362575917)) (node (lf 53332287234073) (lf 8265105225299742343240) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 40134926082057) (lf 3187075) (lf 8781532961585907662860) (lf 40134926082057)) (node (lf 128105521160357) (lf 963862685005709347) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 8265042150715703230492) (lf 125908377247941) (lf 125908377247941)) (node (lf 8657838175) (lf 1130538755796418572) (lf 8657838175) (lf 8657838175))) (node (node (lf 12013723795) (lf 3473717) (lf 891794098670321684) (lf 12013723795)) (node (lf 105564794618024) (lf 1008913531800387648) (lf 105564794618024) (lf 105564794618024)) (node (lf 1679437) (lf 7379517379178834346028) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759301653) (lf 3391835) (lf 7305739406784581795878) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 6420223625954293252120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309199059) (lf 7896107282434980642868) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 138005219115126) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 872488965) (lf 135256306679992) (lf 936823495189987336) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1008895936929988632) (lf 1062963868517204048) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 6420241642551826022428) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 9371954912317672259668) (lf 1827037) (lf 1827037))) (node (node (lf 1006739467) (lf 3457291) (lf 8707908114877520871436) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 1008913530458210348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 9371954881531346681884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 1130485979774369812) (lf 942183) (lf 942183))) (node (node (lf 83418980840614172431630340) (lf 3506491) (lf 891795195497594902) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 1008916280780783688) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 8265060173910305767468) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282128667113555558440) (lf 107760730013723) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5973155865) (lf 3309923) (lf 8560226090190170095654) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 7895981166252251250712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1941737) (lf 639585919782993928) (lf 1941737) (lf 1941737)))) (node (node (node (lf 13221601413) (lf 114852675792889672658419772) (lf 9076861008551869251592) (lf 13221601413)) (node (lf 127005875364007) (lf 819740898585133084) (lf 9076861061328427384936) (lf 127005875364007)) (node (lf 17114325175) (lf 7822203199355556839452) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1130504670667014152) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3473693) (lf 6789149494732342476814) (lf 112710479093899)) (node (lf 15906218125) (lf 918833285130903604) (lf 15906218125) (lf 15906218125)) (node (lf 44535120437257) (lf 8264961092519480180776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 1130511268676403222) (lf 1990819) (lf 1990819))) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 9002758795676143108132) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 1008922877850550356) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898083468) (lf 8264961095818015064110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1130534362313244752) (lf 7315742763) (lf 7315742763))) (node (node (lf 85837127663780156267462668) (lf 3277173) (lf 891813887195267128) (lf 85837127663780156267462668)) (node (lf 12416622761) (lf 7527082313574408159256) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9298122883533751631926) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 6124994647185017716744) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10134560903) (lf 115457138711704186634616894) (lf 9002749775282748817420) (lf 10134560903)) (node (lf 57728185999369) (lf 1134996726765027356) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 7527091322972686172188) (lf 1630403) (lf 1630403)) (node (lf 9298167940976408625308) (lf 738667307118845964) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1006739465) (lf 3457321) (lf 9076861011850404134926) (lf 1006739465)) (node (lf 16040452263) (lf 1008913531129298998) (lf 16040452263) (lf 16040452263)) (node (lf 114912455598217) (lf 9298113868637915480104) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 118207768879251) (lf 3424597) (lf 936838888352776228) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 1144052852273938499) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 8265096203806836424750) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 1130534363923857512) (lf 15906726093) (lf 15906726093))) (node (node (lf 122058542596238) (lf 3506557) (lf 1098979472739041336) (lf 122058542596238)) (node (lf 352283) (lf 9298023787849274884120) (lf 352283) (lf 352283)) (node (lf 135804116066455) (lf 8265096213702441074752) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 6789149491433807593480) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1597573) (lf 140204310421719) (lf 8560172030501967134728) (lf 1597573)) (node (lf 55528894308389) (lf 819738699561877528) (lf 936857582734803014) (lf 55528894308389)) (node (lf 4094074909) (lf 9371954879332323426328) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210304249880) (lf 9371954905720602493000) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110512261111943) (lf 3285391) (lf 891789697939456012) (lf 110512261111943)) (node (lf 15637749897) (lf 1008898681950724136) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 7896125283639350624284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8657838161) (lf 1130494775464869902) (lf 8657838161) (lf 8657838161))) (node (node (lf 29139004465171) (lf 3408183) (lf 1062930883168370708) (lf 29139004465171)) (node (lf 12282405043) (lf 1144019866924613667) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 7379562415175108132908) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 138001058365496) (lf 15638257831) (lf 15638257831))) (node (node (lf 5972893719) (lf 3539291) (lf 8707691956389057855526) (lf 5972893719)) (node (lf 1515577) (lf 7527028270378879615000) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 9371864822732938641460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718443) (lf 6789032397843495747592) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1409392645) (lf 16376463544) (lf 9076734907762302648328) (lf 1409392645)) (node (lf 30239724216359) (lf 1134990677303123992) (lf 9003056057440805912656) (lf 30239724216359)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 9372081014206750490710) (lf 1827027) (lf 1827027))) (node (node (lf 13624254603) (lf 3522833) (lf 1062926486464200716) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 864786790463569966) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 7527046293573482151976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 1130512368053829652) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3522881) (lf 936831194455736342) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 1144024264971190339) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960662733) (lf 9298113870836938735660) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 138001997561926) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462601) (lf 3260777) (lf 1098969576328855590) (lf 101715094462601)) (node (lf 101717107974313) (lf 6641611576436974796824) (lf 101717107974313) (lf 101717107974313)) (node (lf 102762974726248130400518164) (lf 7822320307239519846454) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 9076437670186895654920) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1105927) (lf 139104664395965) (lf 6051198665889813790732) (lf 1105927)) (node (lf 8486322021408760414342) (lf 878307490923020316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 9371729701549977747484) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 74772696489992) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 3178789) (lf 7305739393590442262542) (lf 112711552966797)) (node (lf 1433647) (lf 1008905279020490804) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 9298023796645367906344) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 1130531059885998102) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957683957892) (lf 3440973) (lf 8560118002699601379364) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 1008923975214694486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449698375) (lf 7527136368864564609070) (lf 7449698375) (lf 7449698375)) (node (lf 16040943819) (lf 138002668978256) (lf 16040943819) (lf 16040943819))) (node (node (lf 121508719730829) (lf 3252619) (lf 936849883469054008) (lf 121508719730829)) (node (lf 12416524441) (lf 9371756720948718764056) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 7527172407557188288576) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 6125057697579801018376) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11208351879) (lf 140204310388927) (lf 9076545758776975998988) (lf 11208351879)) (node (lf 101716168335525) (lf 774711505823563816) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 9297978754052024352796) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 828739301008433164) (lf 8523620447) (lf 8523620447))) (node (node (lf 663567) (lf 3457325) (lf 7674593213570546450452) (lf 663567)) (node (lf 131403384971407) (lf 918839888039215168) (lf 131403384971407) (lf 131403384971407)) (node (lf 936859236700815496) (lf 9298167911833444024360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547813) (lf 1130531060959739942) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834823) (lf 3359063) (lf 9002947946860493013028) (lf 100615582834823)) (node (lf 101717107957911) (lf 6420169582758764707864) (lf 101717107957911) (lf 101717107957911)) (node (lf 794705) (lf 9298122879135705120814) (lf 794705) (lf 794705)) (node (lf 16980484325) (lf 1130534364192292972) (lf 16980484325) (lf 16980484325))) (node (node (lf 794653) (lf 3408255) (lf 891820486949388356) (lf 794653)) (node (lf 1548467) (lf 7896107267041817853976) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 9298122889031309770816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 747672310840082440) (lf 69826975260759) (lf 69826975260759)))))) (node (node (node (node (node (lf 155653) (lf 13798732086116386390070) (lf 747672313524437000) (lf 155653)) (node (lf 794689) (lf 3342721) (lf 1044942872669519940) (lf 794689)) (node (lf 2056383) (lf 7896125281440327368728) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 7822338331533634011208) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1122313) (lf 9408965512754617893054) (lf 9002839847275296391180) (lf 1122313)) (node (lf 101716168335497) (lf 864783498371137576) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 7896071240443822080028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 936825696562053132) (lf 17114603743) (lf 17114603743))) (node (node (lf 1225023080049508360) (lf 3440943) (lf 7305793440084505690132) (lf 1225023080049508360)) (node (lf 12953444521) (lf 954870336271843392) (lf 12953444521) (lf 12953444521)) (node (lf 1663051) (lf 8264925065921484406828) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 91268055351323) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282159239) (lf 3539287) (lf 1107975676206186532) (lf 12282159239)) (node (lf 135802102669463) (lf 7526974227183351070744) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206733) (lf 8264961099116549947444) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 138004548026476) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1204363) (lf 135805189939383) (lf 7674737322161552801800) (lf 1204363)) (node (lf 99517145063557) (lf 900803493190197272) (lf 108860241805382) (lf 99517145063557)) (node (lf 12953559221) (lf 7084306414808068325404) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 8265105227498765598796) (lf 778323) (lf 778323))) (node (node (lf 756688309476966532) (lf 3482023) (lf 8707800028486463782924) (lf 756688309476966532)) (node (lf 3154468875) (lf 864785697394393132) (lf 3154468875) (lf 3154468875)) (node (lf 6912925767) (lf 8265096193911231774748) (lf 6912925767) (lf 6912925767)) (node (lf 123709958095056) (lf 78071231373326) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46732801155093) (lf 3178809) (lf 7305658333195195957270) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 954873083104755784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827885064449117683724) (lf 9298023798844391161900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 138001863344196) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410069) (lf 3473761) (lf 7305793449980110340134) (lf 3825410069)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133264076869) (lf 9298167918430513791028) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144045712696983726) (lf 8559919828922833928200) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4630814725) (lf 2072827) (lf 74775381344264) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 756694358065217564) (lf 1071984262045827160) (lf 88859811120682653817520134)) (node (lf 8523341879) (lf 9297933718055750565916) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395))) (node (node (lf 5167489035) (lf 3293461) (lf 7674521152677973508110) (lf 5167489035)) (node (lf 11611234469) (lf 1008901980485607470) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874311) (lf 7379508369780556333096) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 1130534358286712852) (lf 1990887) (lf 1990887))) (node (node (lf 117108525703317) (lf 3260741) (lf 6789149506826970382372) (lf 117108525703317)) (node (lf 101716973740181) (lf 1008918479804039244) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 9371954890327439704108) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241449) (lf 1130538759688732742) (lf 15638241449) (lf 15638241449))) (node (node (lf 828746454143238280) (lf 3260781) (lf 9076861025044543668262) (lf 828746454143238280)) (node (lf 12953526455) (lf 7822203197156533583896) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 7822338321638029361206) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 7674512142180183867400) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543626759) (lf 9335178535360133824700) (lf 8781316788803793485836) (lf 1543626759)) (node (lf 57727112241189) (lf 918820090991370268) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 7822230220953321111580) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 1130537656016338952) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707908) (lf 3211559) (lf 891790800135438350) (lf 918828892453707908)) (node (lf 11142328842320922066958) (lf 900819991971561526) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614661) (lf 8265042157312772997160) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 137998776664086) (lf 7315693605) (lf 7315693605))) (node (node (lf 47832446984199) (lf 3408207) (lf 7305793448880598712356) (lf 47832446984199)) (node (lf 31339772796967) (lf 1135030262339436640) (lf 31339772796967) (lf 31339772796967)) (node (lf 12322848423588385046542) (lf 9371810776238875213870) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792429645) (lf 138005084799064) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 990895282651824268) (lf 3187075) (lf 1044936275599753272) (lf 990895282651824268)) (node (lf 1007677) (lf 9297978751853001097240) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215052822) (lf 9371846814931498893376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 738665111585325064) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286739) (lf 16577880247) (lf 828737104132898824) (lf 286739)) (node (lf 352291) (lf 756694357796782104) (lf 8707908145663846449220) (lf 352291)) (node (lf 1126004373065187498) (lf 8265096191712208519192) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 53332287332425) (lf 7896161336625625464904) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 2751668233) (lf 70926889394241) (lf 882782498684698636) (lf 2751668233)) (node (lf 11342749833) (lf 918841537642201128) (lf 11342749833) (lf 11342749833)) (node (lf 125907840344261) (lf 7527172387765978988572) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 1130533258238197772) (lf 2089183) (lf 2089183))) (node (node (lf 10134659219) (lf 3375413) (lf 7674737328758622568468) (lf 10134659219)) (node (lf 1417385) (lf 1008911876090232867) (lf 1417385) (lf 1417385)) (node (lf 15772262603) (lf 8264952087519248678956) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1130517868027969592) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253401) (lf 3293529) (lf 1044925282094219300) (lf 1253401)) (node (lf 135801968320663) (lf 9297861658262689251352) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 9298023803242437673012) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1130538762775740532) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1597587) (lf 16577798329) (lf 8781541966586139164680) (lf 1597587)) (node (lf 125906229502117) (lf 954852741401444376) (lf 9076861042636729712710) (lf 125906229502117)) (node (lf 12685058221) (lf 8264898035527627112476) (lf 12685058221) (lf 12685058221)) (node (lf 679963) (lf 8265105231896812109908) (lf 679963) (lf 679963))) (node (node (lf 900812294652502150) (lf 3211529) (lf 1062926485121859596) (lf 900812294652502150)) (node (lf 15772000427) (lf 963864884029186092) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 9298122869240100470812) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1130537656418992142) (lf 942181) (lf 942181))) (node (node (lf 46732801122309) (lf 3391803) (lf 7305793441184017317910) (lf 46732801122309)) (node (lf 29140480991253) (lf 963880277192015939) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082885) (lf 9298059827641410191404) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48932092846101) (lf 3162467) (lf 8560181054193896308774) (lf 48932092846101)) (node (lf 31339638497305) (lf 7379472332187444281368) (lf 31339638497305) (lf 31339638497305)) (node (lf 51132995510293) (lf 7527136373262611120182) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958121) (lf 6124958618387998687240) (lf 1958121) (lf 1958121)))) (node (node (node (lf 13221568645) (lf 2072701) (lf 1044909888931430408) (lf 13221568645)) (node (lf 127005875314855) (lf 783712101566103580) (lf 134149009473624) (lf 127005875314855)) (node (lf 17114341567) (lf 7084333436405832597532) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1130493675550572552) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167751181) (lf 3375389) (lf 7674584203072756809742) (lf 5167751181)) (node (lf 11611185293) (lf 864790088998453300) (lf 11611185293) (lf 11611185293)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1130494776001740822) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626117) (lf 3211591) (lf 747687704002871332) (lf 99516339626117)) (node (lf 101716973625493) (lf 963886881576763476) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638012073) (lf 138002668650576) (lf 15638012073) (lf 15638012073))) (node (node (lf 221203) (lf 3391859) (lf 8560172056890246201400) (lf 221203)) (node (lf 106115288703129) (lf 9371729699350954491928) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098995421161226388) (lf 8265096208204882935862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415253) (lf 9002677715489687502856) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4764917767) (lf 69826975227999) (lf 7674584201973245181964) (lf 4764917767)) (node (lf 31338833158153) (lf 1008895937198424092) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 9371756723147742019612) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 1130484879725854732) (lf 16980353229) (lf 16980353229))) (node (node (lf 11745222795) (lf 3375401) (lf 1062927584633487374) (lf 11745222795)) (node (lf 11745452175) (lf 1008906378532012067) (lf 11745452175) (lf 11745452175)) (node (lf 114912455614601) (lf 8265060171711282511912) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 137999716188196) (lf 16443580645) (lf 16443580645))) (node (node (lf 10256777044238889312262) (lf 3539279) (lf 891802892078989348) (lf 10256777044238889312262)) (node (lf 65424633159703) (lf 1144037459110920259) (lf 65424633159703) (lf 65424633159703)) (node (lf 12322920488879004368910) (lf 7822338317239982850094) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13429788191944845590572) (lf 8590942296) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14899396750) (lf 3416479) (lf 9076861034940148318264) (lf 14899396750)) (node (lf 417835) (lf 7822284261949826400280) (lf 417835) (lf 417835)) (node (lf 135804116164759) (lf 9298077853035035983936) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547829) (lf 9002749773083725561864) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138821) (lf 16577781975) (lf 7305793433487435923464) (lf 1138821)) (node (lf 1400995) (lf 878297595049787416) (lf 8560226107782356140102) (lf 1400995)) (node (lf 4362575901) (lf 9298122867041077215256) (lf 4362575901) (lf 4362575901)) (node (lf 12691792317210438565960) (lf 9298122893429356281928) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 79791760605869319544422404) (lf 3195139) (lf 9076680866765797359628) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 963862685005930536) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 9298059818845317169180) (lf 117111747289221) (lf 117111747289221)) (node (lf 8657838173) (lf 137998105575436) (lf 8657838173) (lf 8657838173))) (node (node (lf 14161207443) (lf 3506485) (lf 936830092259754004) (lf 14161207443)) (node (lf 1466419) (lf 1135012670153392192) (lf 1466419) (lf 1466419)) (node (lf 59928551710789) (lf 7822239236948668891180) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463))) (node (node (lf 48929945346069) (lf 3440987) (lf 7674674288259443916838) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 6641584554839210524696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 8265042163909842763828) (lf 14295916691) (lf 14295916691)) (node (lf 7449960495) (lf 5460866824533992112136) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1409359877) (lf 16510779576) (lf 8560226073697495678984) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1008889885857701912) (lf 1098992666073038928) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 6641602571436743295004) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 9372081013107238862932) (lf 1810643) (lf 1810643))) (node (node (lf 80396297311661228071944203) (lf 3375377) (lf 9076842996352382992396) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 1135001672419401772) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9372080982320913285148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942147) (lf 1130494775867523092) (lf 942147) (lf 942147))) (node (node (lf 83418980840616371656237060) (lf 3350935) (lf 8560181045397803286550) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 1135017068199903304) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 9298077842039919706156) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059530792) (lf 138001863671876) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 48932092846089) (lf 3342691) (lf 936839990548758566) (lf 48932092846089)) (node (lf 11511056563710617518104) (lf 8264916047727113371672) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632852) (lf 9298023804341949300790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941713) (lf 8559928836122088685576) (lf 1941713) (lf 1941713)))) (node (node (node (lf 11074183301) (lf 114852675792889672658288700) (lf 1071931486695702536) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 864776894657355804) (lf 9076870070726705397868) (lf 6715398561535624495238)) (node (lf 1564847) (lf 7895990175650529263644) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 1130511267736879112) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552835723) (lf 3490077) (lf 7305658328797149446158) (lf 112711552835723)) (node (lf 103915460010125) (lf 954862087988478004) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 7527136365566029725736) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 1130512368188047382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822122132367603810436) (lf 3457353) (lf 747687706687225892) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 1135023665269669972) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449747527) (lf 9297978763947629002798) (lf 7449747527) (lf 7449747527)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235))) (node (node (lf 103914386137229) (lf 3309941) (lf 8560181064089500958776) (lf 103914386137229)) (node (lf 12416622745) (lf 7822230218754297856024) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 9298167919530025418806) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781667380) (lf 7305586267904576503816) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 11208302727) (lf 115457138711704186097745982) (lf 738667313292935180) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 1134992876326379548) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663171) (lf 7822239228152575868956) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 738667312957390860) (lf 1826911) (lf 1826911))) (node (node (lf 122893) (lf 3375405) (lf 1071934785230585870) (lf 122893)) (node (lf 12819226767) (lf 900825489529700416) (lf 12819226767) (lf 12819226767)) (node (lf 128106595131529) (lf 9371900844932887904296) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268893319) (lf 3473749) (lf 8560226089090658467876) (lf 10268893319)) (node (lf 93696104703966975552176150) (lf 1144052856904466556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 663629) (lf 9298113871936450363438) (lf 663629) (lf 663629)) (node (lf 15906726061) (lf 1130537662458789992) (lf 15906726061) (lf 15906726061))) (node (node (lf 237593) (lf 3539325) (lf 7674737355146901635140) (lf 237593)) (node (lf 1007659) (lf 9371810764144247308312) (lf 1007659) (lf 1007659)) (node (lf 1108007568553951430) (lf 9298113881832055013440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 7231871349203642138632) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1138823) (lf 140204310421687) (lf 8707745983091911983112) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 864780748853870616) (lf 1044943972181147718) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 9372080980121890029592) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 9372081006510169096264) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3293443) (lf 8560181039900245147660) (lf 92919001325701)) (node (lf 128105521160329) (lf 1008913530189774888) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 8265060165114212745244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194929471084095537232) (lf 1130504671069667342) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 46731190509587) (lf 3424567) (lf 81372451110932) (lf 46731190509587)) (node (lf 12148170899) (lf 1144019869408149568) (lf 12148170899) (lf 12148170899)) (node (lf 59929625468997) (lf 7527136367765052981292) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577847527) (lf 891820483057057819) (lf 16577847527) (lf 16577847527))) (node (node (lf 31337759301641) (lf 3318163) (lf 8781478932684030279718) (lf 31337759301641)) (node (lf 35737953558581) (lf 7895963151853741735960) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483134469) (lf 2056315) (lf 936823497874341896) (lf 2483134469)) (node (lf 25841275035655) (lf 1135014318682636312) (lf 9003074071839315427408) (lf 25841275035655)) (node (lf 4362592311) (lf 7527046286976412385308) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 9372081019704308629600) (lf 1827019) (lf 1827019))) (node (node (lf 11476787339) (lf 3522835) (lf 6789068429939049660430) (lf 11476787339)) (node (lf 11068532865973856059428) (lf 900827139535339566) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964805) (lf 7822194198753371848744) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885))) (node (node (lf 99516339626131) (lf 3547567) (lf 1062931982679998486) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 1144024269602144328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510062301325) (lf 9371900847131911159852) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 1130531063107223622) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094446217) (lf 3309929) (lf 91268055760934) (lf 101715094446217)) (node (lf 101717107974297) (lf 6715398552731947221016) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470319301) (lf 7896107283534492270646) (lf 134704470319301) (lf 134704470319301)) (node (lf 111830139851395719213236274) (lf 639585922467348488) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1006706695) (lf 1139548161054703836) (lf 6789068428839538032652) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 900809546141335580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575999) (lf 6715425576528734748700) (lf 8657575999) (lf 8657575999)) (node (lf 8389369885) (lf 137997836812296) (lf 8389369885) (lf 8389369885))) (node (node (lf 774704907278172292) (lf 3195173) (lf 828740402667782158) (lf 774704907278172292)) (node (lf 25841409253391) (lf 1008913530995081268) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852041) (lf 9371810772940340330536) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 1130533258909286422) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957885309060) (lf 3457357) (lf 8707691955289546227748) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 1008923970718318659) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449698319) (lf 7822284274044454305838) (lf 7449698319) (lf 7449698319)) (node (lf 16040943787) (lf 138004279394392) (lf 16040943787) (lf 16040943787))) (node (node (lf 103364630315148) (lf 3277175) (lf 8560226100085774745656) (lf 103364630315148)) (node (lf 7084382990303170461848) (lf 7084369463003828371480) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103367511432038939215151174) (lf 7822320312737077985344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662549) (lf 6789140484234552836104) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355835527) (lf 1148555360443678942) (lf 747674512547692556) (lf 13355835527)) (node (lf 128104447402149) (lf 878296496611885096) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042086981) (lf 9371765730346996776988) (lf 55531042086981) (lf 55531042086981)) (node (lf 778327) (lf 828739305504964620) (lf 778327) (lf 778327))) (node (node (lf 106505) (lf 3506477) (lf 9002758786880050085908) (lf 106505)) (node (lf 131403384938639) (lf 918839882200670272) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1130533259983028262) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879239) (lf 3408215) (lf 9076734923155465437220) (lf 118207768879239)) (node (lf 105015777091751) (lf 6641530511643681980440) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436448841) (lf 9298167915131978907694) (lf 5436448841) (lf 5436448841)) (node (lf 15906676941) (lf 1130537662727225452) (lf 15906676941) (lf 15906676941))) (node (node (lf 6510092317) (lf 3441023) (lf 936856480538820676) (lf 6510092317)) (node (lf 1548459) (lf 8265042148516679974936) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 9371909865326282195008) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 8560036922513145774088) (lf 69826975260727) (lf 69826975260727)))))) (node (node (node (node (node (lf 286725) (lf 13798700558169410289718) (lf 7231952413996934955016) (lf 286725)) (node (lf 1297089473536032792) (lf 734172511369134104) (lf 1062957271447437380) (lf 1297089473536032792)) (node (lf 1466539) (lf 8265060162915189489688) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 8265060189303468556360) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 2751537159) (lf 70927023841377) (lf 828739305840508940) (lf 2751537159)) (node (lf 128105521160359) (lf 900812295390167080) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 8265006121918684200988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1130517865075179532) (lf 1843423) (lf 1843423))) (node (node (lf 1204243) (lf 3457327) (lf 7674728321559367811092) (lf 1204243)) (node (lf 1433769) (lf 963875884313002048) (lf 1433769) (lf 1433769)) (node (lf 630859) (lf 7084360466799689891884) (lf 630859) (lf 630859)) (node (lf 7047274535) (lf 137999850405926) (lf 7047274535) (lf 7047274535))) (node (node (lf 14429642887) (lf 3178841) (lf 90168544133156) (lf 14429642887)) (node (lf 100617327796375) (lf 7822122132363240767512) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206729) (lf 7527136372163099492404) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590605) (lf 1130537662861443182) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1335435) (lf 9372058511608756486326) (lf 891787498916200456) (lf 1335435)) (node (lf 125906229469349) (lf 900827138058944536) (lf 8707908146763358076998) (lf 125906229469349)) (node (lf 12953559213) (lf 7379454319987958022172) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 9298167931624653324364) (lf 778315) (lf 778315))) (node (node (lf 900803497552822404) (lf 3514795) (lf 9076734909961325903884) (lf 900803497552822404)) (node (lf 7181033515) (lf 864785690951942188) (lf 7181033515) (lf 7181033515)) (node (lf 5839052807) (lf 9298113862040845713436) (lf 5839052807) (lf 5839052807)) (node (lf 15101313232) (lf 1130531059349127182) (lf 15101313232) (lf 15101313232))) (node (node (lf 29139004465157) (lf 3211577) (lf 7674593214670058078230) (lf 29139004465157)) (node (lf 1482805) (lf 954873077803057219) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 9371810775139363586092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1130531062973005892) (lf 15503777959) (lf 15503777959))) (node (node (lf 5972893717) (lf 3490145) (lf 9002893904764476096550) (lf 5972893717)) (node (lf 31339772715033) (lf 6641602569237720039448) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327403610181) (lf 9371954894725486215220) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960233) (lf 8707493781512778776584) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 9463472261) (lf 2089211) (lf 8707908112678497615880) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 774708756574732316) (lf 127551939608664) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 9371720694350722990108) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967398977738) (lf 1130481580922486792) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 42334217674763) (lf 3162391) (lf 675618015336906766) (lf 42334217674763)) (node (lf 11611234445) (lf 1008913530592428078) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453641) (lf 7527082322370501181480) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3293509) (lf 7231871364596804927524) (lf 99516071190661)) (node (lf 99517816152213) (lf 1135019264605519939) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960629901) (lf 9372080991117006307372) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908937) (lf 108860241657883) (lf 1908937) (lf 1908937))) (node (node (lf 101165338640520) (lf 3309933) (lf 7305793459875714990136) (lf 101165338640520)) (node (lf 101717107875993) (lf 7895990173451506008088) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098999269653364932) (lf 8265060179407863906358) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 666607517547266056) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 2089087) (lf 6125057699778824273932) (lf 2617368583)) (node (lf 31338833174537) (lf 954852741669879836) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624304824) (lf 7896017197248293535772) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 1130538755527983112) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3260711) (lf 9076734911060837531662) (lf 1171471)) (node (lf 11142328850567594852366) (lf 900819985864613942) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 9298059825442386935848) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 747687700647411739) (lf 7852564549) (lf 7852564549))) (node (node (lf 10256632912558071889926) (lf 3440975) (lf 7674728330355460833316) (lf 10256632912558071889926)) (node (lf 31339772698647) (lf 1135030259721961539) (lf 31339772698647) (lf 31339772698647)) (node (lf 12322920481182422974478) (lf 7896107279136445759534) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68726792429613) (lf 135247849783323) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12819030159) (lf 3219847) (lf 101163660410936) (lf 12819030159)) (node (lf 516147) (lf 9371765728147973521432) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 7822338327135587500096) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549845) (lf 8560027915313891016712) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 548883) (lf 17114783975) (lf 8560117987306438590472) (lf 548883)) (node (lf 417827) (lf 774702703288090648) (lf 1044942874280263748) (lf 417827)) (node (lf 1548349) (lf 9298113859841822457880) (lf 1548349) (lf 1548349)) (node (lf 53332287332377) (lf 8265096218100487585864) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 4899151881) (lf 1729453183732547648) (lf 8560172032700990390284) (lf 4899151881)) (node (lf 15637749925) (lf 954855490918711336) (lf 15637749925) (lf 15637749925)) (node (lf 112713432342661) (lf 7822320292945868685340) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297))) (node (node (lf 12013707411) (lf 3391797) (lf 891794095985967124) (lf 12013707411)) (node (lf 1581229) (lf 1008911880586788928) (lf 1581229) (lf 1581229)) (node (lf 13758980235) (lf 9371756731943835041836) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 138001058037816) (lf 7986798663) (lf 7986798663))) (node (node (lf 1677910037) (lf 3342681) (lf 9076861023945032040484) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 9371648634557661675544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 9371810779537410097204) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 134149009473563) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 16443580601) (lf 9002902895471056437256) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 954846689523949592) (lf 1098987169320435782) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 9297915703657241051164) (lf 12685058205) (lf 12685058205)) (node (lf 614427) (lf 9298122900026426048596) (lf 614427) (lf 614427))) (node (node (lf 900812294652502148) (lf 3293449) (lf 1098955282677694476) (lf 900812294652502148)) (node (lf 11745452171) (lf 1008900885470511148) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 9371909845535072895004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 1130538755930636302) (lf 827459) (lf 827459))) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 882787996242837526) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 963880284506996808) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621353597059760168) (lf 1107993268392067099) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3825410057) (lf 3195235) (lf 891803994274971686) (lf 3825410057)) (node (lf 35737953443865) (lf 7527046284777389129752) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958097) (lf 7231763262812585050120) (lf 1958097) (lf 1958097)))) (node (node (node (lf 10000375941) (lf 70926889558125) (lf 8781713103371979554824) (lf 10000375941)) (node (lf 127004935774343) (lf 810737553593761820) (lf 8781713156148537688168) (lf 127004935774343)) (node (lf 12819292335) (lf 7379481341585722294300) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 747672307484549128) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217805837) (lf 3391773) (lf 738668410120208398) (lf 42334217805837)) (node (lf 15906218149) (lf 878307492533633076) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852101) (lf 7527091329569755938856) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 828744798566572054) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670533) (lf 3260743) (lf 8560036937906308562980) (lf 117108525670533)) (node (lf 134702591025317) (lf 1008922875703066708) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132620) (lf 7084369475098456277038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1130531063778312272) (lf 7449976939) (lf 7449976939))) (node (node (lf 221195) (lf 3424627) (lf 882806690624864312) (lf 221195)) (node (lf 12953526453) (lf 7084360455804573614104) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 9298113876334496874550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300565) (lf 666607520231620616) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4765048839) (lf 69826975227967) (lf 738667310608580620) (lf 4765048839)) (node (lf 57728185999397) (lf 1008892084880957468) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 675616911731638284) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745222791) (lf 3408169) (lf 78073916227598) (lf 11745222791)) (node (lf 12819226791) (lf 1008906383028650038) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147913) (lf 9371864816135868874792) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 828753594659684379) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268893331) (lf 3375445) (lf 8560181053094384680996) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 1144037463741677664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 16845373528) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14899724438) (lf 3441021) (lf 1062950675720011832) (lf 14899724438)) (node (lf 417819) (lf 7896071238244798824472) (lf 417819) (lf 417819)) (node (lf 135804653068487) (lf 9371864829330008408128) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 9076536749378697986056) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204357) (lf 16577781943) (lf 7674728314962298044424) (lf 1204357)) (node (lf 1466531) (lf 810737553325326360) (lf 8707800060372300988486) (lf 1466531)) (node (lf 8389140541) (lf 9371909843336049639448) (lf 8389140541) (lf 8389140541)) (node (lf 12691760790363645214744) (lf 9371909869724328706120) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92919001325703) (lf 3219847) (lf 882782501369053196) (lf 92919001325703)) (node (lf 12416524425) (lf 963877533915988008) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 9371846795140289593372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510288977) (lf 1130484879860072462) (lf 6510288977) (lf 6510288977))) (node (node (lf 945853788350218387) (lf 3522869) (lf 8560226080294565445652) (lf 945853788350218387)) (node (lf 3691421747) (lf 1135012667535679552) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 8264961094718503436332) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375))) (node (node (lf 1677910025) (lf 3473755) (lf 828753596807315494) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 6715371531134182948888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 7822338320538517733428) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 6051162634893771505672) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2483101701) (lf 135256306679992) (lf 8707800026287440527368) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1008913529116033048) (lf 114357799944272) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 6715389547731715719196) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 9298167937122211463254) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3457297) (lf 9003074034455920082956) (lf 9597722763)) (node (lf 59926403964965) (lf 1144008871808360492) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7084324435803647606824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 1130504671472320532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321931657363) (lf 3375425) (lf 891795198181949462) (lf 86321931657363)) (node (lf 64324987297813) (lf 1135017065582231619) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 9371864818334892130348) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353596925313064) (lf 1130517868967493702) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 84122774184073) (lf 3178857) (lf 1044926379995103270) (lf 84122774184073)) (node (lf 11511056563710483300376) (lf 9297933715856727310360) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 102762974708232082422267924) (lf 9371810780636921724982) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1908945) (lf 8707502788712033533960) (lf 1908945) (lf 1908945)))) (node (node (node (lf 13221666949) (lf 114852675792889672121417788) (lf 1098953084459974664) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 864780749122306076) (lf 9076897092324469669996) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 8264925057125391384604) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1130512367248523272) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3522845) (lf 7674593210272011567118) (lf 95118293049477)) (node (lf 130303739076749) (lf 963869282075697204) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 7896071247040891846696) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1130517865746268182) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957885309074) (lf 3375437) (lf 7674674287159932289060) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1135023662652096579) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436399631) (lf 9371765740242601426990) (lf 5436399631) (lf 5436399631)) (node (lf 15906726091) (lf 1130538760359821392) (lf 15906726091) (lf 15906726091))) (node (node (lf 121506572181645) (lf 3162487) (lf 9002902921859335503928) (lf 121506572181645)) (node (lf 12953526441) (lf 8264952076524132401176) (lf 12953526441) (lf 12953526441)) (node (lf 48934106488855) (lf 9371954895824997842998) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 8707538817509052563464) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 115457101795695841518534718) (lf 6789149493632830849036) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 1144003926019784732) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1728707) (lf 7896026204447548293148) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 747674506507804684) (lf 6510338135) (lf 6510338135))) (node (node (lf 122889) (lf 3391789) (lf 7674584206371291693076) (lf 122889)) (node (lf 16040452239) (lf 900825483422752832) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035209) (lf 8265105207707556298792) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 1130517866820010022) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282175639) (lf 3490133) (lf 8707800041680603316260) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 6198808653873847435288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223433) (lf 9371900848231422787630) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 1130538761970434152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 4362313753) (lf 3359103) (lf 891820484265033796) (lf 4362313753)) (node (lf 94905178124558540946620442) (lf 7527172385566955733016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999917328870719638) (lf 9371900858127027437632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 7305658325498614562824) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1204359) (lf 135805995245751) (lf 8781532959386884407304) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 864774695835664408) (lf 1062958370959065158) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 6346436651858344083484) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 8265096220299510841420) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3318163) (lf 891789700623810572) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 1134999476013858856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 9298077833243826683932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095056) (lf 1130511268139532302) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46732801122323) (lf 3473719) (lf 8707908119275567382548) (lf 46732801122323)) (node (lf 16308936883) (lf 1144019866924638272) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 7822284272944942678060) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 48929945346057) (lf 3375457) (lf 9002839861568947552294) (lf 48929945346057)) (node (lf 31339772813353) (lf 8264898033328603856920) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972369429) (lf 9298113875234985246772) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 7305541231908302716936) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630618117) (lf 1024123) (lf 1044909887320686600) (lf 4630618117)) (node (lf 56628003282983) (lf 1144003925751349272) (lf 9076861048134287851600) (lf 56628003282983)) (node (lf 4362592303) (lf 7822194192156302082076) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 137997836312584) (lf 2056415) (lf 2056415))) (node (node (lf 13624270987) (lf 3178773) (lf 7674512145478718750734) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 954858784151855150) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 8264916056523206393896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 137998642118676) (lf 1876163) (lf 1876163))) (node (node (lf 117108525670547) (lf 3178821) (lf 82471962738710) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 954875276826345539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130306155323533) (lf 8265105209906579554348) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 1130533262130511942) (lf 15638257833) (lf 15638257833))) (node (node (lf 828746454143238280) (lf 3342697) (lf 8707908129171172032550) (lf 828746454143238280)) (node (lf 12416639157) (lf 7084333434206809341976) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 8265042165009354391606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543577607) (lf 1139548161054703804) (lf 7305577262904345001996) (lf 1543577607)) (node (lf 1384489) (lf 900805692213452828) (lf 1384489) (lf 1384489)) (node (lf 8657575993) (lf 7084360458003596869660) (lf 8657575993) (lf 8657575993)) (node (lf 15101305045) (lf 1130531058946473992) (lf 15101305045) (lf 15101305045))) (node (node (lf 918820095354028164) (lf 3260709) (lf 8560117990604973473806) (lf 918820095354028164)) (node (lf 61026049777679) (lf 1144013269854871604) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 7527172394363048755240) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 1130534358420930582) (lf 7047258149) (lf 7047258149))) (node (node (lf 1237015) (lf 3490125) (lf 9002839860469435924516) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1008923977362178134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449862215) (lf 7896071250339426730030) (lf 7449862215) (lf 7449862215)) (node (lf 9224444023324234301610) (lf 138004547862616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 120956816359564) (lf 3309943) (lf 8707800052675719594040) (lf 120956816359564)) (node (lf 499763) (lf 7379517368183718068248) (lf 499763) (lf 499763)) (node (lf 103366625961301253300994070) (lf 7896107289032050409536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 7231862342004387381256) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208417415) (lf 1148555360443678910) (lf 7231952416195958210572) (lf 11208417415)) (node (lf 12416524455) (lf 810740302842593320) (lf 12416524455) (lf 12416524455)) (node (lf 46734412128261) (lf 7379562406379015110684) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 1130504670935449612) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435924489) (lf 3522861) (lf 7674674278363839266836) (lf 5435924489)) (node (lf 8781505959233624260750) (lf 918841539252813888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 9372080988917983051816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 3424599) (lf 936838891037130788) (lf 118209782161559)) (node (lf 105015777091735) (lf 6715317487938654404632) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223437) (lf 9371954891426951331886) (lf 6510223437) (lf 6510223437)) (node (lf 15906676909) (lf 1108015258624950299) (lf 15906676909) (lf 15906676909))) (node (node (lf 532505) (lf 3473791) (lf 8560226106682844512324) (lf 532505)) (node (lf 2056381) (lf 9298059816646293913624) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 9298167925027583557696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 8707610875103090622472) (lf 69826975162423) (lf 69826975162423)))))) (node (node (node (node (node (lf 155655) (lf 17114783987) (lf 7305739390291907379208) (lf 155655)) (node (lf 303139) (lf 702645109250031640) (lf 1071964470836396100) (lf 303139)) (node (lf 2056371) (lf 9298077831044803428376) (lf 2056371) (lf 2056371)) (node (lf 53332287348761) (lf 9298077857433082495048) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 2751537157) (lf 70927023841345) (lf 7305793435686459179020) (lf 2751537157)) (node (lf 128104447402121) (lf 900827139132686376) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943859833552900) (lf 9298023790048298139676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114587351) (lf 137998105247756) (lf 17114587351) (lf 17114587351))) (node (node (lf 1543675923) (lf 3506479) (lf 882786896731209748) (lf 1543675923)) (node (lf 1581231) (lf 963875879145463872) (lf 1581231) (lf 1581231)) (node (lf 5167996939) (lf 7527082324569524437036) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 1130511270958104632) (lf 7986864231) (lf 7986864231))) (node (node (lf 14429905047) (lf 3211609) (lf 8707908128071660404772) (lf 14429905047)) (node (lf 135801968418967) (lf 7895909108658213191704) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159329734856) (lf 7896071253637961613364) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1597579) (lf 16577896681) (lf 8560181037701221892104) (lf 1597579)) (node (lf 125905424130181) (lf 918823944382414872) (lf 9003056051943247773766) (lf 125905424130181)) (node (lf 12953559197) (lf 7527028272577902870556) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 9371954907919625748556) (lf 778267) (lf 778267))) (node (node (lf 900812293645844612) (lf 3547567) (lf 936825696897597452) (lf 900812293645844612)) (node (lf 11745468587) (lf 900827139401121836) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 9371900838335818137628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101296848) (lf 1130533258372415502) (lf 15101296848) (lf 15101296848))) (node (node (lf 46731190509573) (lf 3277113) (lf 7674674279463350894614) (lf 46731190509573)) (node (lf 31339638579237) (lf 954873085252239432) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939107644646129676) (lf 7527172396562072010796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 1130533261996294212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759285257) (lf 3514795) (lf 7674737338654227218470) (lf 31337759285257)) (node (lf 35737953542185) (lf 6715389545532692463640) (lf 35737953542185) (lf 35737953542185)) (node (lf 48933972254741) (lf 9372080995515052818484) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958125) (lf 9076428662987640897544) (lf 1958125) (lf 1958125)))) (node (node (node (lf 10000343173) (lf 2056435) (lf 8781695088973470040072) (lf 10000343173)) (node (lf 100617059377319) (lf 774704902311346204) (lf 1108015258624950360) (lf 100617059377319)) (node (lf 12953575607) (lf 6641611578635998052380) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1130484879457419272) (lf 1810525) (lf 1810525))) (node (node (lf 3020136461) (lf 3277079) (lf 6125057700878335901710) (lf 3020136461)) (node (lf 130303739125901) (lf 819754099167117364) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 7822230227550390878248) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 1130538756333289492) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235077) (lf 3342661) (lf 7305658340891777351716) (lf 117108257235077)) (node (lf 103916265447589) (lf 1144026463994478659) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132676) (lf 7084360467899201519662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908905) (lf 138001997889606) (lf 1908905) (lf 1908905))) (node (node (lf 101165338624136) (lf 3285391) (lf 7674728341350577111096) (lf 101165338624136)) (node (lf 12416639145) (lf 8264925054926368129048) (lf 12416639145) (lf 12416639145)) (node (lf 990909030104334484) (lf 9298077847537477845046) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764852231) (lf 70927023792239) (lf 6789140486433576091660) (lf 4764852231)) (node (lf 57728185999399) (lf 954848888547205148) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 8264952078723155656732) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 137997837139976) (lf 16980353237) (lf 16980353237))) (node (node (lf 3154239499) (lf 3309863) (lf 936826796409225230) (lf 3154239499)) (node (lf 11142328850567594819598) (lf 918834384642531382) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 9371846801737359360040) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1130517866685792292) (lf 7852564517) (lf 7852564517))) (node (node (lf 10256777027746147745798) (lf 3457359) (lf 9002893903664964468772) (lf 10256777027746147745798)) (node (lf 65424767508519) (lf 1135030264486920288) (lf 65424767508519) (lf 65424767508519)) (node (lf 12322920488879407054862) (lf 8265042160611307880494) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68726792233005) (lf 138005219033176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14966513807) (lf 3375485) (lf 8707908139066776682552) (lf 14966513807)) (node (lf 516139) (lf 7379562404179991855128) (lf 516139) (lf 516139)) (node (lf 135804116164807) (lf 7896125303430559924288) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549813) (lf 8707601867903835865096) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783959) (lf 8707691939896383438856) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 878296495538143256) (lf 9076861041537218084932) (lf 1351843)) (node (lf 4362575925) (lf 9371900836136794882072) (lf 4362575925) (lf 4362575925)) (node (lf 48933972287513) (lf 9298113886230101524552) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 4899282953) (lf 3162371) (lf 8707745985290935238668) (lf 4899282953)) (node (lf 101716168319113) (lf 954870334661230632) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 7896107269240841109532) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338137) (lf 1130537656284774412) (lf 6510338137) (lf 6510338137))) (node (node (lf 14161191059) (lf 3424565) (lf 8560181044298291658772) (lf 14161191059)) (node (lf 1581225) (lf 1008911876090257472) (lf 1581225) (lf 1581225)) (node (lf 1053954476615417994) (lf 7084369473998944649260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130531062167699512) (lf 7986798631) (lf 7986798631))) (node (node (lf 13745439023113) (lf 3359067) (lf 7231952430489609371686) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 6346436649659320827928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 8523735147) (lf 138005084897396) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1089541) (lf 16510779624) (lf 891787501600555016) (lf 1089541)) (node (lf 8412526040113757855906) (lf 963853888912908312) (lf 1044949469739286608) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 9371702679952213475356) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 9298167936022699835476) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1138699) (lf 3326217) (lf 1107962482066653196) (lf 1138699)) (node (lf 15772016811) (lf 1008900880973979692) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 9298167905236374257692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 137998239793166) (lf 827427) (lf 827427))) (node (node (lf 83418980840616371656237074) (lf 3473723) (lf 7674737329858134196246) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 1008916274136809539) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 7896125292435443646508) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 1130538759554515012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972893705) (lf 3228003) (lf 936839987864404006) (lf 5972893705)) (node (lf 11511056563710617616408) (lf 7822194189957278826520) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762974726248130400632900) (lf 7896071254737473241142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906709713) (lf 7305550239107557474312) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 11074117765) (lf 68727329366077) (lf 9003074032256896827400) (lf 11074117765)) (node (lf 100617059360903) (lf 819744752848519196) (lf 9003074085033454960744) (lf 100617059360903)) (node (lf 1564855) (lf 7527055294175667142684) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3440925) (lf 8560027918612425900046) (lf 95118293049483)) (node (lf 12684992653) (lf 900818892459933748) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874309) (lf 7896026211044618059816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 1130504671606538262) (lf 1990851) (lf 1990851))) (node (node (lf 117110136348821) (lf 3293511) (lf 8707610890496253411364) (lf 117110136348821)) (node (lf 134702591025301) (lf 1008922871206674499) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854107422429315212) (lf 7527091332868290822190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 1130533262801600592) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946329101) (lf 3195253) (lf 7674737348549831868472) (lf 1946329101)) (node (lf 101716973658265) (lf 7379508360984463310872) (lf 101716973658265) (lf 101716973658265)) (node (lf 1098999269653250196) (lf 8265105215404137693238) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329300533) (lf 6051207670890045292552) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 9597689991) (lf 115457138711704186634747998) (lf 8781388846397831544844) (lf 9597689991)) (node (lf 57727112224777) (lf 1008913529384468508) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 7379517370382741323804) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 1130485979237498892) (lf 16980353181) (lf 16980353181))) (node (node (lf 95667109314694) (lf 3424553) (lf 8707908115977032499214) (lf 95667109314694)) (node (lf 11745419407) (lf 1008906378532118582) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035269) (lf 7896161319033439420456) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615582834835) (lf 3391829) (lf 891802894763343908) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 1144052854756982908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448841) (lf 9298077843139431333934) (lf 5436448841) (lf 5436448841)) (node (lf 16980484331) (lf 1130533264412213352) (lf 16980484331) (lf 16980484331))) (node (node (lf 14899724430) (lf 3473789) (lf 1071957874974769208) (lf 14899724430)) (node (lf 1007667) (lf 8265006119719660945432) (lf 1007667) (lf 1007667)) (node (lf 122609976533143) (lf 7896161332227578953792) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 738665114269679624) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 1335429) (lf 16577650871) (lf 882780299661443080) (lf 1335429)) (node (lf 29140078370853) (lf 810731500307120152) (lf 9002947965552190685254) (lf 29140078370853)) (node (lf 4094074925) (lf 9298167903037351002136) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210438467608) (lf 9298167929425630068808) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110511187370119) (lf 3260675) (lf 7674737324360576057356) (lf 110511187370119)) (node (lf 15637881001) (lf 1008898686447255592) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 7822338307344378200092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8657838169) (lf 1130485979371716622) (lf 8657838169) (lf 8657838169))) (node (node (lf 1220629) (lf 3359031) (lf 1044916484390453268) (lf 1220629)) (node (lf 7717953587) (lf 1135014321366990912) (lf 7717953587) (lf 7717953587)) (node (lf 44535388872717) (lf 9297978762848117375020) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1130538758749208632) (lf 15638257863) (lf 15638257863))) (node (node (lf 3825410071) (lf 3490139) (lf 8560118003799113007142) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 7084306412609045069848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 6124949611188743929864) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 4630585349) (lf 16510681272) (lf 9002947931467330224136) (lf 4630585349)) (node (lf 1368103) (lf 1134996726496591896) (lf 8707908152260916215888) (lf 1368103)) (node (lf 9298023808193998979228) (lf 7084324429206577840156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056413) (lf 9371954913417183887446) (lf 2056413) (lf 2056413))) (node (node (lf 11476770955) (lf 3490065) (lf 9076861010750892507148) (lf 11476770955)) (node (lf 59926403915789) (lf 864786796906020910) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 7379472340983537303592) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 3408193) (lf 8560226081394077073430) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 1135017070347386952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 8265096202707324796972) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908967) (lf 108857557303323) (lf 1908967) (lf 1908967))) (node (node (lf 101715094462613) (lf 3211625) (lf 1062940778773020710) (lf 101715094462613)) (node (lf 106115288719541) (lf 9371720692151699734552) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726246480931749908) (lf 7527172402059630149686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 130857723298000) (lf 9002650693891923230728) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 13221798021) (lf 114852565098911132447113276) (lf 8707502790911056789516) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 864776894858919964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 2089151) (lf 9297942725255005323292) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 1130517864806744072) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093893) (lf 3326241) (lf 8560036925811680657422) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 1008905283517022260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8265006128515753967656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 137998776336406) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230218758660702340) (lf 3391821) (lf 828752497295687716) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 1144030862041055299) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449747471) (lf 7379562416274619760686) (lf 7449747471) (lf 7449747471)) (node (lf 15906726059) (lf 114357799878683) (lf 15906726059) (lf 15906726059))) (node (node (lf 121508719730837) (lf 3211639) (lf 891813889879621688) (lf 121508719730837)) (node (lf 12953526425) (lf 9297969744653746339864) (lf 12953526425) (lf 12953526425)) (node (lf 65426915254295) (lf 9372080996614564446262) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101521842143284) (lf 675614719486377992) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10134610055) (lf 140204310388959) (lf 7674593209172499939340) (lf 10134610055)) (node (lf 11342766245) (lf 1144000075715338268) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 8264961085922410414108) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1130494775330652172) (lf 794719) (lf 794719))) (node (node (lf 5435940873) (lf 3440941) (lf 9002749779680795328532) (lf 5435940873)) (node (lf 96218744414351) (lf 900827140743299136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 9371909852132142661672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547845) (lf 137999850078246) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429659287) (lf 3539285) (lf 8781587017975575740452) (lf 14429659287)) (node (lf 101717107957927) (lf 6346382606463792283672) (lf 101717107957927) (lf 101717107957927)) (node (lf 663625) (lf 8265105211006091182126) (lf 663625) (lf 663625)) (node (lf 139104127639725) (lf 138004279591016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 532509) (lf 3383707) (lf 8560181070686570725444) (lf 532509)) (node (lf 1564861) (lf 7822320290746845429784) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335431) (lf 140204310323415) (lf 9002893888271801679880) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 878307490654584856) (lf 1071965570348023878) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 6420223628153316507676) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 9298113888429124780108) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111941) (lf 3326211) (lf 936825694213242892) (lf 110512261111941)) (node (lf 1400875) (lf 1135014319756378152) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9371864809538799108124) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 1130512367651176462) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 29139004497941) (lf 3506487) (lf 9076861015148939018260) (lf 29139004497941)) (node (lf 12282388627) (lf 1144021520621748288) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 7896071249239915102252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130517868833275972) (lf 16040911015) (lf 16040911015))) (node (node (lf 48932092846103) (lf 3408225) (lf 9076626837863919976486) (lf 48932092846103)) (node (lf 31339772813337) (lf 9297915701458217795608) (lf 31339772813337) (lf 31339772813337)) (node (lf 46734814781461) (lf 8265105214304626065460) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 7674476113383164837896) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 1040507) (lf 1062924286098604040) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 1143997876692082712) (lf 1098992666878574672) (lf 88859811120685952419553314)) (node (lf 8523358271) (lf 7895981168451274506268) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 137998775836694) (lf 1728715) (lf 1728715))) (node (node (lf 909820592747806859) (lf 3195157) (lf 666610816082149390) (lf 909820592747806859)) (node (lf 11068532865973856059404) (lf 963865983540813870) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 7527055300772736909352) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657349) (lf 3195205) (lf 8707908120375079010326) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 963882476215304259) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306960629957) (lf 9298122878036193493036) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908965) (lf 1130534361642156102) (lf 1908965) (lf 1908965))) (node (node (lf 84122707067016) (lf 3195245) (lf 9003056034351061729318) (lf 84122707067016)) (node (lf 106115288719529) (lf 7379481339386699038744) (lf 106115288719529) (lf 106115288719529)) (node (lf 134705007206597) (lf 9298059833138968330294) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 7231790284410349322248) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617319431) (lf 1139548161054572732) (lf 7674512144379207122956) (lf 2617319431)) (node (lf 31338833174565) (lf 900827138327379996) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806492703664705601592) (lf 7379508363183486566428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101305037) (lf 1130533257969762312) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891447050372) (lf 3309861) (lf 828740405352136718) (lf 918828891447050372)) (node (lf 11142112669538808283150) (lf 864791194952532022) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745161) (lf 7822320299542938452008) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 1130537656955863062) (lf 7852630117) (lf 7852630117))) (node (node (lf 47832447000599) (lf 3539277) (lf 9076626836764408348708) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 1135024762163740739) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449665551) (lf 8265006131814288850990) (lf 7449665551) (lf 7449665551)) (node (lf 1941613) (lf 138004682096728) (lf 1941613) (lf 1941613))) (node (node (lf 120958896808084) (lf 3342711) (lf 8781587028970692018232) (lf 120958896808084)) (node (lf 499755) (lf 7896026202248525037592) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 8265042170506912530496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 7305649318299359805448) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355901063) (lf 1148555360443547838) (lf 7674674273965792755724) (lf 13355901063)) (node (lf 11342766217) (lf 819747502097350696) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115943860034904130) (lf 7527136358968959959068) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1040479) (lf 1130511268005314572) (lf 1040479) (lf 1040479))) (node (node (lf 663565) (lf 3359023) (lf 828743701202665492) (lf 663565)) (node (lf 12953444525) (lf 954868685058244672) (lf 12953444525) (lf 12953444525)) (node (lf 1044949476249747592) (lf 7084333445201925619756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167))) (node (node (lf 12282159251) (lf 3473751) (lf 1044925280483475492) (lf 12282159251)) (node (lf 101717107859607) (lf 7084252369413516525592) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223433) (lf 9372080992216517935150) (lf 6510223433) (lf 6510223433)) (node (lf 16980484301) (lf 1108015258960576620) (lf 16980484301) (lf 16980484301))) (node (node (lf 794649) (lf 3506559) (lf 8707800059272789360708) (lf 794649)) (node (lf 1564851) (lf 9371846792941266337816) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 9371954901322555981888) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 9002758780282980319240) (lf 69826975031351) (lf 69826975031351)))))))
set_option maxRecDepth 524288 in
private def p40778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2860c25d061e1a9c016810b027607a40f5844f0d12430486290c3032e4d9c876912706ca46ba861d121218644dc892912f040e1b7446d938b80da1cbc4da89e3234f23840748240a24f17541b291a6a1db2f841018bdaa18b47648e791270baa06649b350c181f2431486d90d921821a542ea8199182143169c590ed218a117434c819717dd4e2e0d8869517aa2f841cd8beea713255c4f58962a6f307bc9bb863126f149be172883f24dd48ee91d9387861e4c7a9c2c1b1034a43f282fd06b214241fc82f82070dba236c975932ca70724cc4de523b83c219b4919d36b107147760d886951766305c3b38c04843726e44e38927043648c491d923323b9236e3818705234d086e4db89b913ca271c46d8927043608748aa923322f10876103803b056e0872919c1b12706032c6028c07246630029c1cbb3175e2ed4919c2030fa20ed210dd23323b246bc8b8833104120adc10d53818216055a9bfd37f03fa30643cb8bc6a6ff37fc3cb8d5ea6fb02d4077537b816a037a9bcc1e903de1a2494c846f03be042c016818901a202dc1e3936b08160e1c41a53778c6e18f40ef81ed03de042c05a802ca6eb4a6420587c506454a5694a8644a6d304f49b4537384224dc6391825a946303bc15480b505ad1a9e353820303fe286a353cb0d03fa28c2352c6a70c621a929b7c37126db27ec48dc9e112354dae23786f7093a19a42e181dea6d319a40ef52f788de1bec97b813d09394d9e5f6820318214d969b293670406305c5ea87d118154d9e5f4857d17dd4d960ff81fd1be236243e88dfca63f4c7c9b1c20303fe07e45bf5361816a03729afc5910f8d4d764a589cf93ca273a9adc213055200b29acc36704854d5e00f86d2a6ab02bc077535388d201b4253535191ba27464e389d0a69f0c64205534d84221c7c369534b93ca22aa9a4d27313694d1e4a489e311514d162d7934393da25c64f08970a683012c24d533f8da6211c3e18644a67b30940fc8ce2a677015424d5339887a117a99bc46709054cd64f18948a6670d9c6655331840e0872428c83d10a11efe42387bea65f119c36d84cf09051efe3df8644a65b0cbc36e803f043d4cae36d84d30e614ca61d8932791c2278c49147f38fe6217a071c68b08ae2202070c0e10026038a93cc44f24f11fbe33284890a911f7e3f787df0da54c9620f876710a914a634193208a47148c30e8528a647210c33387e510c54c86422844b11014c7e98f8b8903ee2fba98fc1f303fa3212430c66b10c1056e421885f10c21ef437886d282ab055400a815a851f083c02486f9069a0a3c11940ad815a0044055531d80e202aa98dc055092d2256007889511254c663ac850e8a5b02e429680dea62b01fc98a5317908a201c43f86390f8d4b6e4fa899c8013002400092daa62b11c42f893138e4212d2988c6ed09290a16108837f050a0962987c6dd0439230e108827d06fe096244ec45110f916fe44e88c28b7716ec2df8644a61b1c6412c530b84221c64140825691331bfc39948919246249c448889913aa26e4984c8050d561cc296ec00900024b72983c32108154c163f68834a60701540ab530180aa170c0ab52ffa5ca249297ec9e313694bce44c89890c29001e003800125e60ec297dc10b0311220e4228882a5f3271c49352f788de083c02b802ca5eb163c32252f3826222fc49252f18b361852977c4e525c114fe379853f09394bae9758730922b001c0008914917f279445f49d3913a274a976cea90c894bae97289b6a5d31bec02b8498a5cf266c4a249158262245430a52e593ca236a971c5d10c2913a627492e18e2e4b4a96fc5a717ed0ba617682e908154b7636d8731254a121296dc6152556121296cc9c713114b5e23884aea5a711c4258526d88e24b4a4b3d26d12cd4b56422825b0e3e1c8c44152d38e4a12c2968c72304b14b3e108825aa59b198c92d52cb88624962964c14d027a00b2963c139028e00b292cc66924b14b1633285c6a58711c425a52c188e21c9425a52a984221c9412d496193ee25824ecc9431183271c46049c193b2270248ad2a9117d229e4538914a57f210c43052bd93ca24fa95dc72504b14ae64e089d9128125e64fb8978a53f4a7c4bc48a39146259a47ac9eb11e94ade4f4899e9303269c4c048a1914225f295ac981134e247a959c66d2563109c0f052af928a266c46f52ad8c2a4aae49f92a993ca261a06cc66d01b14a9e48789e1119d4a8e33792a290fb211443e52a5927e27944db52a3886a0782950c90f13c227b294fc9f712154a764fa89e6a537035c0f0529984260854205527b887649ea466c9eb119922de943845e914b229445b529781da07ba94ac11303d924364f5890ca52711cc23a8644a523162c2ef528f80fe12c2946c31925114a2e20a841319254a26153842b08154a1e4f48936a50b10b4941c14103bd4a060fe81f7170149fe0f081dd085a055a93ec2e507d60dc293dc31506e149e60ba81eca4ef1bdc24d527591b249ce4f188e0a4e3280422f8939914e24e2484c8a7121126ae44889ab0d6949be9348872a4db27244fe526b85ca49a64fe92679392241247fc9f711fd4996085802ca4c7163c2e449e993d627a24fac9f713e949861fc838ea4bf18742b3525d93ea27dc49a40d981b2496e21881e091a7229446952598286077a92bc0a1038d) (ReplayFast.packedGroup 6 0x45dc17a8d66a8131d146de49d5905645ec8b8882d22f20a148a4870f0e2e11c41b089d50ba21d1425942858e2e084414293af04b244848bb83610bae1c1c4ea5403905645ec8be917126b34f342e9894913c626149fd50c385e64554132935893ab1ee440289d713aa27944f1893f130a430a179d2e305e64554415882d22e245f48bd91790f72500c8b481af282a024c45588af13ca24cc49f898d2185500e9e685d30e1a253c4cd89dd1002219c3d59176a5c7017c02d941122910bce1799169282a507c04988ad1336239c971917b26764d66a049148a67708249ac52e3915e24cc4c688ab13ca24fca0a882722e245e4861d2e327424cea179d3d72292505c8b893b10e2206cc0308ee7016a4df4a0682f3012600bc00180370066500c8b290f5224211bc08593a321854f861b3836527c245eaa0fc1b322e1507649f85a713ca261c30c541b8e9a1db2a0cc10702d1505e07d906aa82b1c5c238803727b9504e0789411a196503e177930aa81b0824456899b11ce0904a05c2d901dd4ef69de894ea8134c2ca03c2ef276150162f38644a80706cc388805f0baa4e3aa00c1ad01254ffe3d891790dbe45d29fec1af27f71a5c30b452f8a5e19129fcc8070da54fde03093cca7eb174425a53f39266277a9f8c9e5135a1ad29f7c99b13b94fb6108825893a7274c4a253eb93c627529f4c81709694d060d79170a6771bb48b252e38e2e4b8c272916508ce00dc9a052e388e212cc971859b26754f9e104805f26b31c3c9ac53e5870209629f1c467006e121297dc1b725f54f5e9eb930aa7c317c4890533b8b4a16a48b2933b21e94f7e157840aa7bb459427284b0a6974d2c49f53db806e4e829ecc2090e1e0dac12153d7a75e0bbc9ead1770abe432a9e9c2090e22090a9e8c71905094f3e08590f497370f245cd53cd88d21c342e984a6a75f0bc498548db91b64ebc7f0807522d2131c8b853af81ea132c865807b22d1236e02c93af1fc201d4038807322d2448446d846922e217549e5d3bb094d4f2614a80aca75f016407a90cb00f201ec03b914911b645a48908269275e45c29e3c4570d1607b28d3c209234d4ebe23485d5275e129a9c9d39311d14f16382836526ee4d249da53c3859e0b1420553c1869e055a9dfc209032e0d94133816523ba090a9dec99b11cd4eee4a793ada75a1caa9dcc63b0a8d4ede008801b0dae45d436d82d122ca150c06f53b58dae1cc29d9c077276303d486546c98e36209436487a2a75f4eac39853ad933626ea9d5d33513694ea62af9176a74f0e0c8bd53a5806643d4085803722ca11bc9c8802f1dce03d486580b5005a085410993a303ca102a9d1c2cf03a644da9d0c4670dca4d062d284848bf711c427393408bf317e431c85faa73f0204936539d8b1e17da9cdc7bd0dee1b4a9ccc5a709094e369c5938d02d149de2379276a72f01740b4800301254e561b59376a72724cc4de872ca72300d4018906aa71f11a42538167271b44544a64bf9833a17545fc538b8e1a17642535387920a01849c2c9bb01264dfe4cd88ac872b1c8403a84b287270e4c1ff8394a6f301149bd532d840e4cb29bbc20924754d96104836704ce090c95dd3490e6548ee3828069048548ce23884ac83230824083819106ca090c0b491dd91ca44564e388c686bf01ec258435b86be0fe41ad51138cba1a0434f50f981024aea862c1770d1217da85fc1430cd2172285ed0bd1116222467e50bd99f2221c67d50bb8c6e18c4228887ea16b0114051801b01bd42b6408889ca1071c0436c87b90e5626d44f189d51005417e107804f04592e962c286a491fb008c068927e91f320f432b80cb264a1d9c15f854193de075e4e488f88133026404f80a109e213cc273830b0a820a54145827f0d4a0c3c0eb41d9927623f20ebc3f708de4c7c35381d703d207b4318923b03b2086e18280ee83b34c7c0ee802324fe170c41c41d7a63e10b421a86a707f60fdc23784b704ba076410d810b005a075c05f863b03dd075e0f381d684374c7c23781dd0cd219b429f849d0daa1bdc10d80ff26ca42b484191dd2169086e85d905f270a086c5d288db0e612e968b991db246e445419782b7174942ee84f922f2422086c482c7030e61076698f842d086a1a9c1fe83f708de074c0ec8905246607ba482c4b704ba19cc34581e7106e1fdc48290bb218a45c49bb9112a1774e1485d90bf21ea445487c910b217a081c36e8703271542fe85f8bd5182e30645f7832f110e45f285fc2030d2e2f34197917ca1774e1485d869723c142ee60b8c1917de221c8f0490581f242fc34a8905034a06c485d490581f2305c5d98c1917de20f421f888710e227f418289c926fe2f1c48290cd85420b9285fd0c5219a42fc9bbc1a3065e2f541018bcca4770fe40e9923aa6cf1bec11a523b8c72079c05a8115005948ce05a802d01be14c494a41d788de042c0eb80bd0059075e21683fd03ae055c2dec5bd0c8944de05a80daa25f0fdc893c68503dd449606590a2a1db113c229825aa1b711bc37d82350276053c01680d10939150627886a50a81431686d80f923b14306226838c8a830c2c27384f309e2026404f80a1052a0a2c13f9387247611bc860830308a61a9c9bb937908de02d417580df005a102c2a0810d03bd430691d84b726fa11bc919854101a243040ef50c3a532)) (q (ReplayFast.packedGroup 6 0x6a40495433a74a024aa18c8af126626f444c91770e3a12d2a17c5d5094d4ea602f93a9042245229f2c62f12fb25f44f08992a753017c02e914922424e0e1bf90f8a69702e4322528f915e24cc4de8732a2e71b6448247078e464f92256c8af27061cba042d383115d00369a5809280174ea404284b722e61c5c238928f095a45cc4169179105645ec3dc87070e1e45c410493a9010a12dc03485d706d620144ed89df138e24cc47288c904860974a1690f500163f8403a93ee801712b48b9882b22f61c1c1b5870f00d220b48bc87b922e2175c40289df126623240ce8169001a1eac3d8917722ea1b7c005542d820e064c0b453ef83764fbaa02c5ed280950ae25b92d2a51f4a3c890542588e201fc2f884b28e0f45cc9d4871708e2021425b87072291507e0348190a82b19942e45413a64e0eca4ebc717135b11c44d644ada75245cc38b8085096e11c425689ad80ea12c2256c9ad229245549d48471010a12dc8b98fe100be09944eb801100fe44841b284ad22f61c3c8b885d709aa50240c8916522f243d437685e78b86126a256c9d7003e00447f0917327521c5c2388085096e3b9c8b884d522ca1bb424d84990cca12b42f385ed1012191428586d2895b4ea42389173010a12dc256540984ca017c387942493af4ea404284b725c245ca4d6d17327521c5c2388085096e1c1e04084b080171c1c3a6880513ae277c4f28933135a232435a800b02d14ea6a0494131fc245a403790cb275245caa09d169010a13248b8540d834e0ccc99449bf93ca26faa04d169010a12dc8b99171099212ec7f0916500960a6405353a98f564ea2a01c6e50b5a1f52994c26506ce4ca499d53ef808e02a2986c6830d4524a64fb892907e90216042930d00ea3f8403d93b0895b1c5c256530d810a01648b99169261a4fbc038807322424524388882b105a45c48bd91790baa4f343dc836b06914ff608381930b4e010409853efa2e6021498691691fc220ac8b8917d22f64fdc2e9894913c626149fe530da2d211a402c9155261a01c4039912122920d943889171033e1754253894d138e231c0b5530da2aa45a402c8fe122e24fbc8a4930d27664482986c5d526194fbe9d78fe0a61b11a4986538d8bb20da49c6530d84ca4c329d7c07927614c3638890c301570d949e94085a2e602147f094290155262e4ec93588b9f011c05240ab810a3f848b9916908d202ac14d85cf014645c400a898b27a24e9c8a4806d0e22129c4a589e5127e507c4169178931702147f0917301560a6c2e780a3008e43d48b89169224201ac0c994028b9f45a40428fe122e602ac0dc912100d6062ca0140aba2d245549d7930d22420a6405580a309e6011c8b8916521ea06ac4c585cf22914c3603593ef0156028c98684f3008e45c48b290f5033e17549ff53ef80d611a412e828722921c441b293d311d224cc4a884a70baa45c29d7d15522d2062c9f784f3014245c48b293af036a43d42d3898b2292504c8bd882722fa1a948bc835b0b961a5c1998d9a931711a4108871904b20d841c5917b0e1a174c4c553afa2d245c40c5912100d61754a04870922ee4ebc3889148a81311a4a0484a6a61b0d841b2930ca7df062c9f79121036a45c4a1580a7008a41ac07990cb281e4524a069414a8574fbc8909171036a455412e828722920a14a06917aa7df062c0358299014e005c025804722ca43d49f791712292175438c825906c24ffaa14c4710e2e13b42585427842243e2a12d33b0f724fce40293f311d1508e40b8392a84306d4054541f805e012c9d09164a61b4524108930ca82f011c05145cfa2ca45c48aa90f50b4e505c8bd882722f20d6c1998bd30b97172c31985cea82f1c4423485d306ce262e2d380410c2a261c4c589e5133624fc4ee84850d562012a0ad41322f50a160368284a82701b4a08c5d328124f32a06d0f522e24554413917d0d4a45e41ad86970666364aa04c94913c626149fdd3fb22f94ffe08385a702d21854464893313194fbe8aa83650e2201ac23491710baa129c4a7894d1336271c47388c727a605a412e810721ea4f7602380a6a7af069487a53bd834a45c29d3c5d10ba64e9c0c45359807a041c2d3812d839e04b243cc87910ee07ba9a0c46f09354b8e0d89170a1874ef425346af8cd20772272c0410b4e041c2428169127a021e4f188c4810b45cc042808708e21c5c272941f22aa20b48bc86e527b9139604284e5105a4ffa272d155010e505438b8471010a1abc35480f521964b8ca07914904ca024c456899b11ce4cec121917b27c2209c259917909ca1b948b246ad86ca090a043d34122d201848b88087105645f49ac917a810f45a48aa808720d64e448614087a2aa45c48b48061010a1ab489080f5274a432ca0780868d5b1b5435686a90baa2754253917b1292209c4f19179130a1b7c372861522ea45942cd846f00a2150c24e50c3a826021e8a48265010d275635686ab0d5217649c583690693253c9f7880485d70bac20542f386920d0c2054087810a1aa404393d722910a169e693bd2675021e03080931152278c8d390cb281a02d4a0b408585e6022c04390c322e220b48bc8085280645a4415917b04ba1c5c14291490e1e11c48be89d50d4a03d434b90cb281208e49fa86970f724fec4c3898b13ca266c49f89dd274220048b2886709ca) (q (ReplayFast.packedGroup 6 0x1c0c87a84c722aa25f48a4826726124594142917b10f2278c4c289b50e621b542d5859b2693186434b917c8b570214025846f0b56126a43cc08500e20824005870308d223844a482430482129c1b082d90ba20624011887901de432a43cc0e50abe45dc43c86c892fb002c26390f50e0611a4042821100e625f48bd8723269244842ea84a7129e25344cd89c71376231ca16836104b20974a1c5349a1ea25f48bd808500e609fc1c5530980824cac95285e692fb002c26380850ba64f344a489e3130a18542cd85a90b4e45e48b286f708de012c24d8085009601cc05185ab813202122cfc04108d226dc4da89e513c624fc4a48483090a129c2d5859f0cf61414317897d0bbd4c06133933b25a34d24398528f81463f8600980ee871708441c592d097f309fc0424b9b88d24e32456c27f22910bb644a894a810b002c7f0808504ba09c48aa82ed00c24ea48b442ed9fc2002c042825d04d24524176821101021c94a03825685db002c8b48fe1010a09a48a4821104e2455412e82ed28824482176cfe1032a22b47f0800b010a45a4381846909960bb42e884a7129a271c4638269229209749d885d104220bbc129896f86c205aa176c00b1fc245a4042826922920844138915504ba51040058fe1010a09a48a493af05d923f610883810e460952176d12100163f848b484cb010a09a48a4821104e2455412e872922e213fc5fc83c904a60bb417781e891b7084412c825706ee0ba2464c66d11f922b60058fe1010a09a49d791488e0f084438340859fc2002c04284df22e117064ef852f900a1aac396425b93d625ba042cfe104b6452402f800b04b6452438285c108e202148b88fe1119243d446d91210bd217bc5cd91650a5e26ec4cd88ad035e4e925cdc00b035e513a46dc25b2292002c38287331fc245c4042819d0ba226d44dd89e31336231445680930006059a464cfe122e2096c8a4800b0e0a4a3ca1a425b8b82096c04285d122e23f8413e94368bcf119c36d93988b8302142e891711fc2002c394916909fe11a43818061094e253c4a4899b13c626ec4549173286a45e487a890526561b548b2846f00aa179a12dc0851fc245542e088c900b2017c02e805b2292448486582110e4a0bbc0c3825a919345542e0847122e23f840d9800b010a236c46485e90be217bc8bd8701289e459429789bb133622b49d2452f80aa002c7738731276a1b5436c917522f2170c24e853f0a5d23268aa85c1001645c40428fe10e524484464917b173612ac0409149053a4f8440b8cca97370214005917122aa17047f09121119245ec5cd872108e206cc980943b0016513ca219164a603002c7f09171224206cc4da89bb13c6266c47088ad0d5a024ca2591489737455400587290422452414e93e1102e29fa46dd1550b8245c47f0800b010a43d4a1a88af126626f446d85f12879236e04285d122e23f848aa81b321ea50d445489e3118a448408381668b8345c49848fe0810b45c47f0800b0b82236c042917b0e022e6c0db810b276601fc9c892fb22920d84104805f048623a449989bd26014ece5cd800b010a45ec38088db0b8245c47f0872922d213fc03093cd0ba6253c5968ce113360f1c4dd92fb26561cc48b9801122ca1b542f39178973702148bd88db0b8245c47f090f5173645a49c8914900be236c7f09171010a45ec87a8b9b22d201fc238800b286250d29c8c27d27052e6e03093cd268e50d2042c8db0b823f841c1808521ea4ecc97d40858b82236c8b88fe100162e6c8b4872100fe20a4461917922921b64382805f0e620214a1a4b9b835200cc00593870db24f5246dd1711fc2002c890805d1736452446d917b0bae0daca1f48dba2423f848b8819d0b8201745cd91492866024c9c888db00164484a288721173645243828fe122e201740ce944f22ca11bc25a54518b8245c47f0800b0e5245a427f85d517f20f64670543380161c1445788ad1266266c4de88e70e624e5436c942fa2f64f564149178973745c47f0819d0b82002c394827d173645a427f85d519c14aee234942e8b8345c47f0800b0e5245540d993d508e24aec03f85c122920a74382805f28a245ec3909432a8a33f8402f800b26cb1c149b25433801645c4a27916528a226ec4cd88ad286551468b8944322fa1a9434b8a96a89f00dc9c2932a800f3b9c2cd8007066616ec8bc544d8f7e19140898598a5773f848aa800b224201742e091490e0a4aec35648c98bae2322a25d3911fc203d4865944985de4df22e0d3d501024b022dec5c10b79510e0058731276a1b648ba917927361d4c44c9176a7ab45c47f09155261306cc8b48061261244849ea93a581264ecc9d253099fc245a48b881b30baa510a464c36903364c2449988c8a6131c04984544788ce1212a22c20904851ab610487050d59510e005870308d23f8403084a71292278c454809300064e3aa20c37f00fa4ede9db8252a7ab002c381928ea6e301f4108838b26e14ede17782f127a9236e00593b711b550fe3828209048623a44999309937a277c98454378016137c10890f927060d84a1b912112660674464c8af11924e5aa1ed17b0e021ccaa1dc6a90e6950e6399800aa86f277c4de800b06c20e048bd870126114c06995873122ca1b648bc834f26014e0e10893829737084487c838122f6175c5cd54358066) (ReplayFast.packedGroup 6 0x43d2121c70504124b44121409f80160214273916522e212dc238816500e20d84462914904221c94a1392a904ba027c98a84b522f617bc380930921ea042c01690ed01d607ba462c4b7010a45c427391650016059498a917b02d60d9c8aa870506c21b6c0388b9b21ea011c08592fb0ba2430c39889b9138e262430a859b0b4a2312861c08502ca01c40238bf984ba028a5cdc4b7010a45c4273916500161c144efc6db13bb2004449416b80161c140b28085036a06e487a915504ce4c220b2c08502ca44840b58063219601ac8b48725131b01cc108827f05de095a0b5c16b010a0594039811d131a1c94a1549d5902e20d20b5d17122420664005912102d60594042807300d645a4392825922f6175c38092d3096e139c8b286db0e5626e44e3898927f505ae8908199224202140b2825922f6175c1418211023a43e41b0807302d6277425b84e722ca4ffc1cad41721e905ae0b280850506084408e90f906c201cc392825922f644842eb800b037643d44ea916509ce4b4a0b2d12122e206640429121229205ac1ca90f5008e0594034811d00ea14ba242c085008e002c36d8467004602d4835803d090a4e842cd88c5a78245e2297c29501450e56034811d010a45c40b28075010a0a5429780a282cb002c034811d010a0e542739165096e45c403a8471037643d40838893127a278c46289df02ca0dac989917a82cb01a40b249df8ba2059a4c5c075258524c631783f51262265a2f3c069041250b48ee923a872b45c40428395037643d42978069023a01d414a80a68a5f021402580450a5e45944c5906a8a5f0214005802f0096459426985e6872b0214034811d00ea0e541b5917b0e424b4a1cac069023a45c41ca808500ea002c38289dd04ba4ddc4748933137a277c969800b0e4214bc8bd49dd823a0e54042807500164fbc05490f5009645944eac4670db6134c27248c788e21744257416ba2424524034811d001645544c6826706ca12dc9bb88e5138e231c8b8819f02d60e562388395010926368b89121023a11c4042800b22aa067c4ea914904121c141338365247623a4499898d137a4cac39891650daa139c2fd859b0c2a0e562e885d7072a45ea4eac085023a01d439292d30016084408e8725010a01d413f825705e245dc37f90f906c245c48909155033e139c8b286db13aa45ec2eb816b118e271c4dc872a93ab084408e8725010a01d413f90f908e24fa24bed3f50c29224e02085e68a7f1c74969411d823a45c49eb808512fa4484005811d0316011c08588930daa1b6436b86db22f245d48b285c308de054c24e853f0a8649fa449c97d2242042c0428071001645a48b884c7112604740c5870308d223841339155274e4f2a470c70311c24bf4482497da2e2066408e496f889a4a32498c9a71261224e8a48893010a43d40238073023a062c24d4949864a055a449d3bd0239096603982830e0d064649988e8823b047400591690e0611a40429171098e06440dd81b522aa44842ea84a7129e266c473825922921ab613386ac84b302140398211001645a4381846922e2131c08e8191036a44842ea84a7129a271c463827f11261c8c4b78258912702148b8800b22d2131c08e8191036a44842ea870308d2129c4a7899b137606ec8aa917b13aa1caa0c8c00b22d245c42638085023a011c3818469112625f489085d5094e253c4a4899b13c626ec4c286150b360a54051801d02ae0d3c0c8497d9126002c8b49171098e021408e80470e0611a4038810b274e129c4a489e3130a18542cd815707a2028a449c893001645a48b884c70e0611a48aa826712fa44842ea90c30d5925f68aa916922e2002c263889304ce021408e870300e2042c47089e3136a1cca470c20908d223844a48243094e0d844a2c5d10311224e8a4808500e60474023849b84fe028a241c03d0196120a08ed1710936452408e90f522d202144a291210372224a4a2c00b098e1c0c23485d5094e25244a689e3138e26144638615285a16a41b5942e9127002c8b49171098e047487a80850e5201c4449917b105245e42d48295128a012c051494589ee172c5fb48938016131ca08487988d201042d6848510034eb44a245ab8312008c077449b823a43d400591690e06021403982830e0e45ec8b884c70ba64f344a7894d1336271c4dd89dd118e126c1b0837f285a448224dc085050601cc383917b0422002c12c871f22ee45f4433872b0d5620020c8d1790db21caa08ed0f5001645a4381915522e2126c8a4826703224554005870322e2131c1338733001645c426389b9138e2624042807121ea4d24005870308d226d44f182670412238412082d91372271c49389b713ca224c8be845d076a469c08e812b21964d54007449ba2d216ac005915522e2131c87a870308d20214108807310f2448408385d51736129c8bd8949129a1c8c4f189c7130a231c30a942d0b3616a42d3836122f2459412c86f708de012c050849a90f302140399169001645c4263870310f209741c5917b0ba64f344a7899b137627744be8361100a1aac395497d810a09740398211276e45a243cc08500e6002c8b884c70e062fe41c5917b279a253c4cd89bb0e6516ae8b8915521ea002c381897d2292099c2d58191a24217540c845ab801645c48aa897d2292099c2d5917d0d4a1a5c5ce45ab8016)))) (q (q (ReplayFast.packedGroup 6 0x1aa639a86a90e6549b634281eaa47726d4395409f80e6027a8eec5c324ed469e03a92d6a18701d4861517d850e029a8bdc68b03e145e628680be801f44540075177a54a45ca8bad1730db601044db92bd288d45ce36d872ea2e3145c99747bd90721ef441b516986c220928b2c66303b9436e00390db22d6130c8bf51558c7217228a4c2f122431c7c12b50f98db6241287ac6d70e5943b6460800ea1b71364260916ca1971c9425950c38e2e12ca272c19309c9236e949944c890b01dc242427d84fa236a835c06b271d3b9e38293be97f3132c9c34b9b841e436a241c467090527de382930093d7017c99449e5834a4d624f1c267278923e620f88f893c3015c97b49db84224b524e6c8490c8902162378084939701e404f452f80de14ba4e4c4c722e5271e1b394089367017ca0649b188de4e6a4d7c469271502ae03680aa934f081c98749a5907a4c923f9c8430fe5266e336929a90af20f442b421f840e087a0e8c1c903a111fe233847e8903119c240448788ce121a4ccc39b24f509161048244894f11a425342418412090211fc209047d24ee229929690eb20fc43a4871907e21c2437c83f10dd214e41e885290ab20f442a4873907e21ca449c4d31125042649d8108924324ec49048d59276235245cc93b117124ae4d3892a92eb269c4d24969934e25d24aec9a712d124ce4d3895c913f24cc44f48d79266235a457c933115d226e4cd889a929f266c4a740b3939202ca4adc9c912b5254e4e4895291e3272447848b5939222d23ddc9e10f75243e4f0890e91df2784477499593d6265245dc9eb1175225e4f5889692af27ac4ab492d93ee24b248bc9f7122d265e4e389da911f278c44747bb939a1eea4cac9cb0f751ad64d986b4932726c435a4991935e1ad2317c9990c5d263e4c9862e925f2654317492d931e18ba495c9970c5d22ee4c8862e87eb24b41fa48b1925e0fd244bc92b07e9042645d8108816722c4059400f912e003a447c88f001d226e44d800e913f227c00749bd8e3a48ca4c4c06d27a525f626493f686bf11c41af493f842243b2493c20f26cd23a6423935e843b1b8c10e48c588e64c62430c84310c1230e136932c915b11bc98d488188de4c4243fc07d11851f1e42387c68563084c158487b908a21ea431c84510fd217e422888084af084412b425584220952287c4730a1d08d610782348467083c119422f841e08ba118c20f0461094e1088252892f11bc24b449d88de12723aec8490eb92176421885e90b7210c42e45ef9086216a259c47109650c8e10a83228b3311d42cc422d841e08b22e7c84310c512662378498892b11bc24a438b80fa0e2a2e0c721284912c603e93d0872b01e4a0740e3908a038a0b2c0812551047623792e8810b14dc24c400b805a1b1412b40078962001c042816500e204741ca800b0e52028c02584f6896304741ca8085263a059208ec085000e45a408e806d115912be2c785f2872b001c8b4811d00da452403390cb010a0594038839504ba12ba1cac00722d20474036914902ca021403390cb00e20e5405084af85de1216108817504a50e56042816500e2001c8b4811d00da452400581b521ea45c438184c726124594025809e82d705b4016409f84fe029a003c007010a059404f828325c6455204fc165013e09740429171000e062c03881a50729027e0058085013e139c8b29171096e4524382800703160594038930921ea011c0b5852f22a905ae8b881b1000d027e8a4800708e202140b28071095e12c42f485ef0d8e1adc38e917122ee06c48aa809f04ba4fbc9eb409f80161c14003818b08e202140b2807102d6432c04f916509a64cac98489b721ea2794023810b127e1214016409f800e11c4042816500e23b9c02584990bf61994322850d034a4f3c0164007813e02140b2807124da027c042816500e2002c8a4870522e2001c8aa81b9124e17048b284d32612173c87a45c1810a05940dc8071009614ba0b5c08502ca06e40058705041201c403282dd048223a449989bd2656459402582950151001e0b2809f010a01c48b8800b22921c1413388c50b82452404f8471010a059403884af27c2002c133917102d6059404281b521ea027c2388071095e05c425886b70d8e17bc02585fb093200b428680068b83452404f8471010a059403884af27c2002c13385d1262a45ec382933b11d224cc4de85c0924f02140b281b900e2002c12e80a927de012c02290f522ca41ac2d384d3039e2fdc3578b80918b0294025804722ca43d4448c4d3261105ae8b284d302d512d60dc82952639027e042816522e223148a4828322aa249c0da810b008e1c9404f800b09ce459436d84b708e201c498a84b522f61744380897d0e6222444dc83b1138e0c944c492f102ad25f6042892702ca01c402381b517f10a0e1419382924f02148b888c522921c9400584e722ca12dc238816500e243d42d38893127e27944c3897c918b002c382809f010a139c8b286db22e212dc0b2816b262a45ec462804702162e6c49385d10012166c2d2815722f20c941a7915504ce22441d8492782ca042c0428047013e002c27391650db612dc03881890146097439892dd1372166c4e38157124e0c941dc83b122a92e6e042804702ca05ac00586db00e22fe412148c580161c1404284e722ca1b6c8b884b713ba) (q (ReplayFast.packedGroup 6 0x28c0dd911f248e169c0208483096e224ca2392510dd212d48c64481859247ac03780c504ba223c05181b92282491c0dd911f090612dc95e88bf0902279485b488f89ca470c24180c500de004c024918d04c6494427684f5245648f42a980ef05ea494a272c2c923d6120c25b80c504ba01bc1ca898d05de494439282530db648ac1b0837f22824a3c03584670376447c92385d509c90b26062825d00de3e04447918d009212d492882672386263417786b704a608c4119831905920b0c45ec44f081512d6062825d0092120c27a86ef247a08c4165931c8907031412e806f014e00bc0248047008a463488f90b70dd2120c25a91eb111f09b412f9251072a470a25ac4b5248e45042d389e513b2511a241c06f2816494492384cd097648f4274922a818b031414c9251111e483ca05888f241e0314145918d053249449f090b704fe120a447c0c50516463414c92510dba272c14a91eb04fe470c037888f096e0284273922b27d201b412189b506ca4f148a0802311c1223e02580c50516463414c925127c242dc01d86dd052a47ac13f91c300de0294447911f23ba06d492a9141066201a410f92750d59223e062829523d60a64928828b231a1b744e585bf918604b697289b70e590316037924724f6447c9eb9251072a470c9fb920f0082169c0968013009201148c690b70dd24fec056818b018a47ac197821f11ba23040e78132818b1ba42d3804108ce082425a9141020e01a44f288bd0b7e230444788df12864cc40628486a7f701bc25b84ed288e5024915412d80de029c25b812ca7ef012c27980a6a7af4f8485b89cb248e49ec88f806f1122483c9e5c04b014e13c407f923ca4f701bc02380a7014612dc0c581b5025a450490784f109ce13cc91e922b24f64942096c06f281e04b492883950532470c05384ed09ea48ac92393cb016a4f1449e8481223e06d48a085f90baa4fec1cc839306ca333a240c0410b4e1204a2385110dd24de4165918ca79748f498ec0ff216d04b64e5812d248d272e37e8705131a470a096d3e1025a4f5c91e412d939648ac03784eb025a4f2c05349cba81e1c0c98e933525764fdc8a0412da7c242dc01e940f031604144e5911f1126169c4a188c10259272e36d940f0376042c8f591410e6226d499a92bb245613ac4e593ff2385503e03780a3014a0a6413f925123864f849e58705216e008c9f489b7136a4af49e29171245613ac91e5409a78a24f29e5d3e1216e09fc8e18705279648f48b892bd136e4fa29e5d3e1216e09fc14a828b231a00ec36e91c323d601bca0484eb014248ac036931d279623848a054098dba1c1405293ff223e4bac46153ff836a450403493f586ca4c62241c03b0dba470c3829173136e4af4972848326614f8602280b527ea48f49ff93e104fe0a5414591c3231a1c14a07920f099e5022a07d40f09b2491aa07c6dd0e0a47ac037872f136e26d44dc92e5278a4be4461922b223e139c8ee80a524aa062c0da833107620d948a053e1a7fe02d4022806f014e12dca07918d0dba4f84907846f09ce491c91587030e5e26d499a93c52576470c8a0821105de4efc12953e1a81e46340378045014e12dc9ff93f5247a4f84a0491c30dfa2632a07c06f008a029c25b93ff27ea48f405a82cb01be08c435b848b131a483c9f091c2a7ff02d4022806f04ba4ffc051918d0596417c06f80db281b050421694078cda077a9fac0b5008a01bc9fa825d01464ffc8c682cb20be037c06d8141085a14ec0ef53ff80de098c9ff53f5816a01bc9fa92530dfe0114a0380a705164634a06920f08de021429b86bf26f24d8424b802d059e4da2a06d4092817134c923540980861b7439789b7257a4b9499b93310a220acc9bc5407816a01bc25b84eb09e248ac907931d278a4ffea2491c2a63b1b6c98e53fb837647aa9fbc1b51122447a9fac2f501dd4fa6145918d0dba1cc29f0c70527c2028c8b989b7136a4af493992471126447c0dd81b523d64ddc8a053e1808a4f5e8bb90b69293010ca23821f0b3625229ead0f101f248f29e9d173241d4f46382826904814f3e48c83708aa3017c13494348a97152c31a8550a62349cc9e2898900464c429e5c71100da08242349273266a4f144c484a7015e0584447539980824e629e2c71100da49cca058240a7830bec38f92cea2430bec89053bf82fe00b28bbd17722e14ef64db92bd0ae64cba9c5c6db27154aee03592baa74f1f6436947578f724e84402899712850b1e20582c70eae4e9a9dbc1d711614ece3918256a7630abc36953af8bae20129d6c5c309394ea63ad93a7816e0ac29d2c515265d4e6e2d381930c294e662d38480a7231b6c3954617a79a174c30b538f8cc217ba9c6c6d70e554e2e4009170a70f0de40c4537780d21ab29b3c9b70e554d7e02280a2a6b3507444953558e3a4b0a9a4d2bd136e1aa2996c45726531a2c0f7532586c2090a955d2ab08fd4c764da8904a63726ec35453198db6090a989d2bd136e4caa988c36103114c3e36c8730a2e300f48b853018dca511a97ec44f03e14bde31d86a2a5e3114c0f452e9884e077a971c44903d1185e4a692d90c2d4b7618d8114850f0a1c03980a6a5ab0c7c08a52a9905a172294dc66d03b94a5e2e3863f0a914a3613f8073229149ee03585d50e06129c4a692d90d2a185a39ac3c90725) (ReplayFast.packedGroup 6 0x447c027820f0b3e09f491584711dce4944062800f20a202d403d802d020a2e6c7be8093115249cc04382c30ba206040b391409efb003c828805d00be45048e1818125812e6e00781a120a10bae13e922b17360bac87842c380f6003c82880ef25860b6439282c285d7013c238820f00f602d4016810d1f0203bc22993a305d52e6e00780f520a1278616e93d08e672e6c06d459f84fa48ac0079051006e483c01a918d0df6021491e80011dce4944929855721e202d403d80ef05b2167c4da927327a20bbc8e1459fa4a63b9c92886ff018a1cca042c4e3010909f6007905100c2494c77392510dfe03147be8f7f04fa00bc028804d241e447c36d872f22ea26ec2d3937f0b3e15760c7809285874f448e1427da4a609f49298ee724a21bfc0079051016a0b0c91e92550aba00d401b8033231a483c88f853726c227849238077257645022aed253001e41440308ee724a21bfc92a855d0ab2129c161923d018203147be8f7f27a6447c0d0809311564af497293d5241e14dc9b0937b056610c44d381df231a19a437d849ca7a7495405a93d3248d4f5636d93d4a7a7003c828806124a63b9c92886ff018a06bc95d8093228222a49bf8077021626ec9e291c3042200b423793d2a4ab0b0c91e800f20a201840628951129e22bc4dd925501264f5e0d79246a4ab3b9c92880c5001e414401a803700664634907911f0df614dc24e85c3248e272492a44ef8dda13bc04251dd80aa4772042c05101094f56a2393370ca2162c9e5c5252723256c497429185221bbc98ec34b04654bbe04092eea5e70cc497952ff80fe4b82979c6e7043d4bae1978cc2a4f7142c3ae527586320e42773c7b51dcd47ae97f83b09dcf48f4174c00f02024142161c55324a50316929800f20a20314161925106f642dc027918d04c20ba48e1437b801e03ec82842c38022004c007905104d209bc8e1918d009e42dc161922b0abe43c417780ee8587003c828837b23d5031692980c5216e003c82882c324563b9c8f5c0f121e13b9e007905106f649443da80fd24790dee03d825d001e414413491c305de0dde39282568587097400790511f02154c91e855f21e21ed4928826904e209bc8e191eb231a01e4177825304ae0ddc1bd86b7046608c41a382c3081503160079051018a463413091c304de3b9c928506b8aae48f2773c00f20a20ba61ca80f521e1031612e800f20a23b9c8f580c5238609a41744ee784ba003c828827105d3494416582da818b09747c080c484fb157c87840c5818a0b2c118905f0d6e1ae41a0827d05d2006c12a82b106f6102a062c3470189272e020832f043d25be0348365288923664b8898e91831be411946ad8c6217da2dfc6b725a512d60b88114815301c40dc80a880cf0a4c024807300cd0b6e377823085a7169ca234193865e230c97f83b4818b0b4c11640678e321bbc9f68257046625bc11840638df608ca007c0c521e2019c88f8193238601cc13f800f096e0b6c24180a7015a483c0248045231a42dc10380b1248e12ec9159427219605f41e4914123d6018c19788c0801f064c8e1928d24a60314878800f0d59120e02584f1014d0cae37d8230801f064c8e1928d24a609fc0398067223e003c85b8045014e139c276920f248e494437f89de801f064c8e1827f284e0d840398067223e031487880b100720b6c27590cb014e02b42e8804b0092062c0be920f231a4504233820700c6041c007816885b70314878923d0906064e06290f105b649440c984f509da272a164c2cb0461064e0c980710b7e031487880a7008a23620c9c2db24a2450425a8067223e491c0c9810705921c442ea906a85b716fc92382c900ce447c062870505b6099c13191eb231a0a3c02492550b520cac915888f2282064c6b2d2bb0baa2796979894c911f01c40dc80a2865701d444780a685b71c142df9247059203148788067223e0b6c8c680491122483c37d82310596236216dc70500ca3df47bf803f0dba27944d3821f082e0cac39889b524e65114120844105ba0b6c92989290f5a23cc91e80ff057d279638292ea9397272c91549d9809208b246cc0f3216d0b2625b80c521e20194033911f248e0b2492884c70e0a134c915920f00ea012c053825d052a0a2c8f5918d11862364939824105ba14fc92942c985921ed491e48c18082119c08390ed27f91ab62af922a8b7f019c88f825d05320a54145925123d6463438286dd0b7d019e0339246893701cc24d4067808e031487886ad228201c40da810b118248ac03380a5014612dc12e829904fe0a2c92891c3231a1b7447049cb8aaa48f2460c071018a0294447c4eb27a91ab6164923d0d5a1ed492846ad8d5a48ac2ea815d0bf20b2491e80c521e2131c38192bb129e26ec44784f12722483a447c1e908a603a46b246ad859248f406290f100c6011c03a84eb014e097414c827f052a0a2c92891c323d6463435683651dce1b74471800304864b94269821f241e0cc48ee925489cb01d427680a6896b48ac242c0752851120e8e1928d0aae494a164c0c501f243c2062c06f018a0974164920f27ee49449f093cb216d120617784848593031412e806f090612dc16491eb09ca470c44780a3037606e488f9247228212044a584b5128623044f290b727c24944276922b0e224aea25ac2c923d601bc062825d111e))) (q (ReplayFast.packedGroup 6 0x205c1c85525824654928bbc703098645daab3c7d910b955963ec87c6aa8f014caa3556380321b4aab0c061094d557e1a98158aabb11bc23884fcaab71c0439855598a6a1262aabc4cf22ed554e030826b2aa5555613295538366024a704c8671c115546360878aaa9f174c9a354198a3a135c99b418f80ba063ca0c49a7825a269a3f9c667085e1fca4f2c5d313ca4f323bdc34d045d1dc63b8877b0da555363448817030e17daa8ec4350cde547495f87d90fe1552e33480bd016a19141fe81e0aa934a8c02694fe891b16042468500830b06040c2802caa8f0d4ca8c55458c96527a3f8c7790ede1b4a3f0c7e10fe21b4aa98c2a101d254c2aa1c44f0d12061c0f655418cea19e46fd553fa54619bc21a81df009a12749b587790b9d54f638b92c2aa77113c0ba81e8aa731a240bb81eaaa6f158ca9ac8a312fd54ce344817703d954c6222879724dd54be227818303d154b63bf854e87bf035c0f142c18c7e18ec2fb42bd85820f7c15e552b83f22952a94d1fd206612fc90955278cd21f94a8e55258ca61f4442b93432a47162c30185b2a7c3195c9f094aca9ff19bca7f552188225442a8fc66f2a3b10d442e51879fce461c134914eaa371ca441a54ab8cde52aaa8cc6f9046954063379500aa2f1154a8ac80f0d0e218aa89c1430d5d538621694e0934b192ca2b89a4aa230a8415f550f8b1624b2a86c2470725541e3d09506aa17050c2e3550982f60712a83c45510bd54163319284aa0727ec4385501828253fa986c661261953fe21a81dea9fb1e5c17254fb889653aa935c79724d621d2a7cc72304a953de06081da91f30a8447c54f58fa20ceaa37c4290cc251bc42e54f391fe23caa5dc3d7297553c621492bea9df18cc2fb54ed8cc651f2a75c42307961192a74c07904a5539e2e090cb071d5276a4e89eca9cb243c19c54e388961192a70c14103b5537e37a8230a9bb0b94484856693e71074a0787d111aa27cca5654db8f861662a6cc0c12979535e49488f3057553561e68464a9a701f412954a5882e0c541ce8217066e529416054d18dea08baa67c81110c5533648d83f4a99708e416f54c9884e514a950d2a10671531e2c186a4a98b160c32f930ca9871974a0854c187d60ce2a5fc427297b045c0ed54bb884e1192a5cc8fb11a60742a5bc429286d52d637c86f50b9d52ce21494b18efe2182315c33b1216244c49489690c5616caa57c667085250baa56c7670cae215aa55c435257d52a632b89a4a94f10d492c54a5921e23daa51c7d128f552863d090aca93f1414292549d92e216ca127c24f21811dce3be87730da5526e21f8870a9330e9c99c50f381d21e5c879549788361f444295495a7fe177aa49c42528d5524624f85f2a8f310cca3c548fa2420e4aa46c22106a9522e31d854c93e324ac4f854898676521e4538976849309241c65485882a22dc4295483a56a0dc2a40d3fb0a3d51fe0a485c8a8fb1a0c350547b8836512c42954798cc25162a3bc6f7093151d638f8254a8e7164c08a547191aa25daa37c44b0d0611944148862a8db0f5c232546ba54619bc16892bea8d305041ac546784420d5aa32c58f0be9518e11c836ea8c31984a08545f8a0a159aa2ec14906b1516e933891ca8b31e0495f545793e225d434d54558d0a49e2458c315047222c493382e0a8a7111c1e18464a8a31c84919544f8cfe1414a21544d8f2e21caa25d2a10675510e43989670acd510623b81170b8d50fe0a781dea87b25e44aa543ba53a214aa1cc93313fd50de3f3885ca86724ac4ff543192e216baa17c7e510b950ae25085e2a85319fc25087ff0c02162c2ed54258cc64ba2a0ec7ff10e1505e18a8928a8231a04350540f882e1944066940b82520742a04c65d0d412426484896aa7ff26044ff53fd8e4226b29fdc93313e14fa637c822ea7c327bc4ad8524a7af014c11653d58dde08ba9e9c66325614f0633181e0a74701fc96b5383888e0f042325123a2464e0c036806b1fa14e0e8918ff500d23f4a891c05d00be0184891534780be13243888093268e129a98dc5a70c324b64020894305a54ab60d585a700824ab4a2353018dde4b060248230a18713b486151eba5e60cc48f55265809a05640ea8644a4ab01dc93252538e220902928c58b126104360868322a48f0dec205523d80f24f02174c89712020b92007c2e9001d48ae03d853e801b00dc0d9800d2741483e2d69300a38700dc5fc518d8ace228c497512180f244828a0d37f1376447e3828730a1e3174491950b7925223cc15f506b806613541695051809e08c2007d23d0f5a003a082c6fb02090a46029829092931ba44a44f818d1207ba7bfc01104651f063e083229efb01f41bf93ec9dcf014c37c835304652e6e4bd85da918b014424b475b8df6015c24e459f81722312256c6b90562102a1bdc75b05610bae01b809285874dfc98d427d82160d2c0ab427984f24e0a0b3c289069a08ca082c057268103169529336801f003c1bd90b6801f3b9c928800f20a2031426f9246818b003c82880c500b643c402f91c300b25122062c1671dce4944082918d0dba167c92986ff018a003c82884ad0125059e00793d720a10416062800f20a20bac88f810521e2016c0b39435248d059e08290f104fa48ac9298ee724a21bfc062937f137645cc397920f0daa0214835410585d6) (q (ReplayFast.packedGroup 6 0x48ee40b818707211ff649a89f528991fee3fd87fd135648eab3cc01104a50596a7c816504a601f42fc56779fde098c825567581d20b9a16fc2df07d60db2b39d673075a0e8c668567397c20e845ce5351a6a21f524edc68b08ae276ab25d64b1ba549f634580e32b3607b40f7878d0fee0574072927cace31054429566f8fce547ab36c42f0fce564c3bc9608acd710bca5856698cfe21c2b33c3ff2c4559960bb81c0acc71fb40a4835aacc31c6c412565f8e8a13fab2ec7812b25596e3f5822506b5563e07187992b1d5966949815aacaf088c1aa565584460d6ab29c7850b9d594639195d6ac9f100416b564d848e5652b25ccf9047235eab24c78d0fee575aa26c67f2899591e22b868b2c4d59160378077037d590e3a58838ac8327bca5641338af611e4291412f8266000c097563f8a0a1284a9b563d82920c6cb1a55ff842a57fa944c3a115d94a0e215845329c24a0c06780d50c6218dc49d92890059522e318948a85572124155840a845710ac11587eb06ad05ae0b9816aac7701bc053532988ae039499456398c024a42b1bc7b70e8e0c42b1ac16d28e558ce2bb84a10ac5587648b88ff04720e84b0e5631838e070403880a6ac5f163c85f528986364a22b06c0ed2c1908a6114814506b558b68d9913906ca4782b15d4a92c534fecaea43df82960f7ab13d62329c15876a3183eb05bd579e07184570d165874af356258f92214ab11c1ef016a578aaf3c79d0f3210ac22b868b03de578caf380b50efb10ac3be822b05ad588603e8256ac3f1a2c93c561d83de586e05d95e2a5734ae43b656198276052c01656178912152aaeac6570ece5752b0ac58b2b3145d62d69174ac2706140f656118a1a578a4edc9db00f24ca22d5d59b102216aab07c48b13154ec620283fb27615836075802c8a6b13fc29a84fcac1707b494a81888f8f0c743e349d393a6483ab04c35706b2581e0298230ac0b2ab455886d2ac070c743ee9316ac03195c32d8c9aabff0c6c01655fd95e20e8454d55fb8fd620c2afcd5d31be1574633284892ba21712aecc2a1083e195c3b380cb2b8a23ec499949e90430524aec481b9042206aa1fc66d085a50fc4cd81df12762324afbc13b005957d64c5801100964b0c27f55ef83be57bc0f053b1a5324ec420555f3809e0b6aaf5c43d2bd557c603c93ecabdf013406f55ed83c2077c026937aabd710ec6a855e9a6ae1b4c01380eeabcf2114345845703de578c94c802701761b4c18e840aabcb11bc23884f6abc707b40f7807701dd5786028849c8b571a2c22b959b03da07bc40780770b55577e0118188931714044c584f6abbb01cc12955db8912151aaecc4890b950d061a0840aabaf1a2c43d481b90361b4aad6c6692b595756065949f8ae6527aae2c7672b890b2602782c8aba710b4a1f55d18c7e151aae7c1490b95573636995c72b9709441c755c9868a0b5aae3c80b102a1b4aae2c0cb057d570e49988faab8310b40ef55bf8f361e7c369473380ae1cca1bac4bd06e9562e26f958aa5bf135496f556d8e0a55b2aaac05f2aa9554e2649552a6b3134c9ac531989a64c62464c0131191567633a959c927f020449f55bd8dfe4e32addc6d92ab5561e3739586aa4b106ca9255b9885251b2aa2c58f2a1554b62b89544a8d719fca9854698cd654b2a33c42d28d14e1e219946a93c310aca33455189be1542420c05f13c10b4e02082d2839704449c34109839604223ddc8410f752656420899481670734059541d88865072ac9c42f2b25512603c9448a4a701b4929477b8df21deaa4bc653292d538e21494e2ab6f13549ed520f8082483aa56c41f295950fe334943e935f01ac4d755b58892449a9d6c42724b14c0637b93ac8657015c195429385264c02865c0812195249e02b8926ab671124a9954c1a9820ae2ad8c6850d4156be0f0954901bd56b60ef81e1016a4b22ad5c2472181507633e941cab53202c40a8770ab4f1a0c2288862ab4b197c34ec5830d39568e4088390ab431e840714e879d0e1912a47c45703dd04c6345845711060f240ba948f22f500e605880390261567e34286a2ab3b17fc948559b8d16115c43155998a0a194431755978c6218e4a3fc7ed28fd56560ba844f0719564e3f3885aab2310a4224946c8f131e24430445588aa1e8443e53f9901a4fe2ac7c4570d16038c431879d27f145ee22b917a86eb00dc36d8bf90e061b6c4828037136e26d495e9335288e180cab0437386ea0f941b9493f8e4a4b0c344893f03d90fbe1f783ed125d0f8e1f183e1125d54de33d858b2a6e1772ac6c0350dba2fe29e8c05f27a1562e36d880127b5252695e92e512914eb602a93ac93af13cc4eb531984ce4c62ac4c071021606d40c45587866a087aac2c01125a54b469688240ab070d9412152af8dd2010c95752ed8aaa4bb2998c0430dd24cc213dc27b05a94d5e0109356a55f4cdc9579330a5bf06a496f49cb8dd2272aac0c6db266d55fe271853502390b5602782d4aafb014ca6f557b80ae537aa01c9d10fa9274e4e99402aaf306d405142d58dea0b5411854df859a537aabbc1af0125059e37c8166aaeb170caaf5573808a029aab8c07d06fe094aab7c16704660d2c2e4556d8dae09a4397437781020dda876c7070bed04c68768130aab306742ea934689e31bcc02584f12ab155ae25e90f8aad3) (ReplayFast.packedGroup 6 0x1f6e3ed970ea847199ca1157a185420b82bcfc32b29a2417c2a547df8cce1f7c42e579da53a2152bcdd05f27ae076aaa2c6692a895c4e33481e0a6eb0444205524785f24dd218fc023063e491ab2dd71319a233241cd8cd687a30f44b2d57998cd2171ab2cc457108a10d494c9658af2f035409f81da870f115cb3f9515031104461c38110af2b566c21396b508ae1a2c0f683832d4a4cb407188450222102c17c93c303b6545497d5009a01203fc0808f98a01341fc07d9008af2729ac0fb8b0caf2329bc0fb8b10adcf004cb73578f837207b2bc6d7112d0d5e2e02480a2a1bb4344864826321b9558e0b386f92ac55e26191840a8f0f1e1c3f1885aaf0f319c0fb8d88822304443e25751995e07dc6fe47c58f8a0c8a30fc31508320724150844105ca0ba448089030c3e233447a891b03a20ae41978370a7bf19fc0749750a6db110c3ff93df26da518aa05c41928155d7ea7f81352ebe54eabc1c21719ad502e32a940a8ffb1ff422f43c5aa765e0c1e257858de21fd2bb1c66d027e5d8a938d27128395e0e10a9782a50f10541cd9497250e4ce2bc1c3f9063e266cb0642e3a8b60b8abc0d26905c55dfe3f6945caefb05ecbbdc06f0389584e3449612aef31e5c9b7489f808a06f2194c1c9113e0ca40e8577781b2365abbac26320655dce22193deae77047cb9d567b888a59eabb8c68927395dbe9f494d120be249cb81d3d72e055db69f494d110b55dae00e8156aed35654bb3c2ef2a755d96207833aaec7035c0ee5761881e104468555ab863e56aabafd5492c195d760ba81c0aeb7105442a544ba8965d3abacc80910261dca99fc721267d584631d9610aeaf048ca91575585425b6aba9c2a1082e225aba8c7972e6d5d3e20d8856ab570f1cad5574da9fe55240ab478988661e22ab3c4332acd5d2e219840a878b091c1e29594ae93008c00e80eeae8f0e7c1b8462785ca53744808627112d505e2209416ae8b0c841c75743862a0ce29b7c44327be1ffc0af936eae8325e4a14573f8fea20c2b9ec7d10ca6048ca3d53df8cfa4f7ab9dc12319455ce640b8836a85f199ca1757378a0a15cc2b35735808a0372b99c31f07215cc63bf85eeae5f1ffc4cc572d887610fc6ea572b82ba0702a72d4e507e91e163358784ae531f9441947858f0a5c9e3f185eea74f19ac430885d0eea1e149d357258e2e1b4ab91c3f907215a563f28838a8471f942f74187889e061a194c32f06524edc15c489f882e227a1bdc39b1ba90be617c837a913f232c468892903ae0c9e1f583270571049622187ff26de507208cc119024a227a098c81102610f9ea9d81752d2a5652173c6ef04650b8e17383e705c505f640b817d28460ddc2fc56178b02585ab90c24f0c7e1fbab65c2172d955c7e09494f4ae3b1fa441c571b8f56038aa51c65b0252528ab8cc16d0645018e02b8062ae2f233c4878336ae2b01bc0775713ae26360c1d38db0ae270e741d08d88ae23005400e80a2ae1f1fa4369570d873a4682b85c04f11815c26012801701b91f5e21794d48fa71f5c35587d2ad075c1cb4180deac9b0f3cb2657078036004406f5705808a027ab81c6650a9e18fc2e656f1ade201241aa505182824144a705673ace636c45f783a519ad5c0603e82fcadff099c80156fd9cc6213472f56fb855a03448bc48518c1237da15ac2b510a15be623b8526adef221c6a1424f89124b120c1c183049d5bd6b158de8ade758a4a564b6d9622221c5b656f186aa5b8411853df8ffe21d2860c84927bd0bde17b90c0a77f060c9df564d86325932b77c04d009e0d6ab76c42f286d5bae3459622a5eb199497a56e988ae588ab73c01101dd0dee05d837aadcb004caf156598cde52acb2c875301c50f7e336842d07bd5b8e9ff85daacaf10b40a59656abef574c216866d281a266c46495f72b8148ee227923aa4bb4974a0e5051adc241441aa54cf88a2533ab70c3550df20d62b6fc07f03115b761508e252db7111407487970cfe15ccb6cc50529b95b5e20f82bf0a83150442b4249889e092245ec31911795b561ab86f52c1149ae33f926aada7032c3b382bcada3519c1ff94eaad9f0a84b604525857e42dc47d862d12661492b66c88728d559560a29654ad97031cb64c2a10571177e2b386290bbd5b1e3a28838ad8b0a84a7ec44501d253f2b61c44903dd5b0620f94ad0a8257120c3c689030e07c2b5fc441088a3752b4ad69507215af67f88fd904da3feab5dc79d10f95ae632086370b8d031628e80c4ad6f096c2d9544f8f2e15cca2754438cfe510a0bcc179049d5966421959b01c61a2c38d9658ad6b112423256b38036094ab58c63b019e02fab57c737106d5ab62ca88090fba1f1ab55c6372b815aa625e9022ad4f0c641c656a583da01dc0f756a38856052c06a81daa6bf028c9af804703b55a864f389f528395a7e08a969d8c7207b2b4dd37d03d15a6602280a4acef59dc80156979e323ddc1368eeaad2b1c8c03c8256ad2701bc9be56918b321912452c8a5120d5a3e1a2840a9f6f3edc4268fb4a51f01bc947568b888a5a2ab46d1a1200609ac8a9568b8f2e19fcb3a926910e95a2618c8811071d5a1e0388188ad0b51d4a7c887cad0700540c4568180e64fb2124c183049159fe408959aacfb16948e652918c064a421b7c8ff122e0b84433836eacf723fcb3ac7972ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc277c73f26821264332827b1056209c3da87b1243248fc4c285c125de0e54b1691b32ffe001c13291ea89db1cfc9a084990cca09ec4139055205e4bbc2e090031fae067c03483650f6a1ec43d5898520a60e543858fef0662097c1d89327288905a60b484c109921ed481d4169a08613140b4406780ce410c25f920880cf12ec26490208007000c03387b505cf0b9c90484b924690b9e24f84c1305d019e001806723f2488c26687b5305d0a1e95589c480cf1c5425b89ac80732a5c9448b0c800712dc00184ef0e7e12649a0827b104e139414393f7015a58ec8d690e3245a427402c8071031644d41b280390526019c01d825f23d500e613d836504124274332873f104e1e0c01c825f00ce0b9c3da84ec8073062c91680390466019c01d91ea8073062c2cd832508560524a2e91111502041c01c44ef800613bc27285772431021e53f8a83073629f2033c9d722dd000e25b873f04f620ac413808709de248c260923f0c26000c1ca8006800713bc033828727ee02b4038818b227258b42ea8002924713bc4914087810e1ed4491d2350f56154c92441698f6a48d2043c4b7098258ec3da90a701e6439a033c25f050e46ca001c06b1eb20ec4492892325ca49cc04380ab02d246cc001806725e6001a309c32504666072276c54d0c7e51fa13dc82b23ca09ec27684b70e8e4214309901113ae475c26091e10f5247bcb1d98328c27136c3095085a3ca0044025901109b613248f084e923ad261e03780a489db20ac13d89872022275c8eb873f23ca209c8f884f309da012c14391a10e2242148948d6503160a64056508584f620ac4c3901100e21d1c9fb49879056261c84280fd0c25261e415827b09de04048f049858e7e1c542a6945125c2142c404935689db166c2d4934100aa44021cac2cb065509ee41591cd23ca209c8f8827b202256dc4a388af006e609c3da91e109da44a40ce805d0126097407b80fd21be42141ca91a104c2458430ac2cb2be513b641587b523c209ec276931509f113b62e084ec84f7609c413882b23ca59f48e691f104f6184e3da91e084f709ec2e890c309db475c2a987ab23dd09ee37284ed23ae09ec34a861284f71b944c38985257a4cd423f93a126a6145428b8043234247b4842827b22c113b627685c10f6244a48f68515033218529a9c71126a560ce2af90deb04f20ac8e691e50e2a12dcc135831a39e12ec8e3582fa40212ec90c582d8e1226aa87ec33521f960ae22b81ecb053488c2e09427227a0d948dd567dacfa47c2c13c4bb09aa609a94ed29d2935609e80889ad23ad609628e82b71a0d608e7f7884d1fd560862139712a7bb5c3c9ee515baff255ca8a7d14f1fce403c12f8ffca29f456c1358265229d456e8ad826123314aae97384868c2b4aac30a581f8cca1712c0ec007247e0cc48f0581ba196205ca1358198cba171431c86a0b02f10a442d56138892584ac0ac65d24c5604e1eb96c6a8bb0c641dd945cb023114c345932d03da05b4b06580f8efe508ac06d79f3017085c00358098e2e48caa4ec73b09ed1dd63ba927a9eff525c3e8949c84ab095412986b71efd601e116822f00221adc9f64b278be62c9ab44c3bd2d115b461e596d0b00b0f64b21550b8cd2542aac6c26f2b19554e01a95528f0f10cc3c35655879e5952c01c4272d6958d609c9634ac031934b00544d888a5132c00c65d2b61561e01f9586afff00d400348e180da2382458c44111614c4603b9310a983105ca6054e780fe539ab55c34b2d560d02bfec4431a99355621f843d08763552596c41f10a52c9e5a58b2d0bfe2c9ab31c3d32cc52d2e302860b1695002e108800a896b04dc25a57fb8dee1272872c10101f23ee281cd03901ea4392bfcc01b0022036abfbc7250da55fd66f985ff1bf15fce0288498abc3150caf057f184de09848d85007a00a12f480357efa39612fc8e957ed84a601f40f557ddafb6405cbee903cafd71adc25957e98c7e18d42e457e781964f82bf2c023002a037abd1c2032f455f8e33785ce8aff15f42bf8c8aafc358640ef57dbafb6480c25f921aafbf5f6c80b97dd897a4092bedc4cb09ae47d2becc64b0c923792bebc6f50f155bbeb77937a896b165c25a57d5823a125445686f706b55f4e33792a3016a56babe8c6eb0dde0d5a5bac1ff03f22dd2be7c6ed26815f3664480c91bd95f2ebe58beb0c0e37babe5c60d0bfe2fb295bd2b710a55f26327864b0c92325abe3c66b0a8d5f163bc877f09395f0e1e981c6abff10b4aff835906ae083cb0c57c18932005c36944b5863612d2aa8c6b72aa15efe326864f0c963272bdec20303f231f2bddc20303f2308abdcd5d708ae5ede2e081ecaf6b1934327864919495ece908922f099640c2b5ec6f30929578637995e0a36b1474693517f8826104420a8c42a2b301d402480a6868f0124b1d4341868e0d028a6c1f918d93f967f29159229a098c13796bca2b33f9413882672d7945367ed826922853f967f2914d04be09acb5e514da32e09848064fe5a2b245341328fe4a29745fc8a5826304de3fe28a5cfe304d2452a8bfd17f207a09848da57b182ee17d2bd7c07700f25a9abd6c0c9186d5eae326864b1bd5518e2209462af53193432586491c3d5e9e33a85daabbf006caef53e18ece107c9f057a585421492bd1c1ff143d5c3e00e801102b1) (q (ReplayFast.packedGroup 6 0x3a6c03b937d01fa39f22aec4cb0aba55b43d98f108abb017c4da927304820b643d68f130abe3a6c03b937d051b03ec73e419d9dde0a2c72880ab04ba06747848711097e1d1c787828d1e26157c74d917300ee12fc388805f136a26ec9399335278a4dfc4c484a700460bac1b085d103160622146c6db0516394425f8711006e097439789b7257a56042b9828c833b2124423820f08e2067478786ef2e490676777820f01560a2c728805f033a3c5c387825d09ae45cc02f89bb26fe0bac0d78f0c851b1eb4785419d88e209744248643108e18f431b88450b8217c4390933f096e209436a874306c2090c78740ab8516097414680ab1ca23bbc7878ecf00be1c142ae8f1710062264783917313764dfc175819d1e1922661458e51051a3c3c40187051092190c31e8637041e11bc37d933f1e1222644da933525763c3244cc28b1ca20a3478788030e0a09744638f1511320b349da8f10918f1c1498748998c7a083c23786371092190c37d933f1e12551c75a80332ab23c32401c4d709963c1c784872121bd157614580ab1ca23bbc02f8ecf051a3c3c12e939511ce49cc9bf89b50616157426f8f0c8abb56ec78a95471d6a00cc2ae46ab80621b5ca0c45ed8a3a4cda055c28d0516097405585ed0d563be476c805f0e1e4f9c0cd88e726fe200c7928037012612dc84289eb064a22641859519046a3dcc35b90f1138d226600880531d7e231ca0f4803851a3be40cd830b124e0c944f546ab8156226438085ed04ba0c2c73786a90e5a137426b84cb0d561b5c769836727ce23944cb880310ce3ccc493832513d6066c89e4ed39dea3bc4779957f1df539be4da89b9137649cc97c937f27ce3b2c02e836903360ec41758325124e3bc244cc0ab0e0217b43fb828d04ba0c2c44c8ecb1dfa01740cd87ad0f4e3bd477d84dd0dae1cbc41889bb2a8e4dfc75980330125226602f936509be135c2658f391e463d7c38e90de8bdb0a341458e5d1c9e392412e939524e626d4472899706ce1c14145872d0d5620142eb8e5a81570a34145825d015617b472e8e4f1c92399438293770e4249cc86f89b51ca64cac72d45ed88e22124321863d0c6e083c2f68ef91d963c0402e819b0e424cfc86f86f91de23bfc1758ef71cde22aa2f6c05f0bda1bf43908f751dc24ddc0cd88e724e64dfc4da889909be3d9a175c4d705d517b602f84711092211c10790df0da61b5437c85ed1da61c1402f95830e623b4476f8ed71cde26da769c5ed1db23c947b9819b006e024c4558f5b1cdf4af4adb45ed8bda3c9471fc4d51eb517b626f84d71e4502ae146840708060e34145825d0bda437c88d91231cde02ac72e8e4f27ea394a055ce6f015638fa737c847108a3b647708ed31da2429c41285d1094e4eacab540ab86ca066c73780ab26ee3cea737c847108a2394473911526fe4e5c04985d1006e20947974e3f9df23b2c7798ef103361b6c8e145ed8516448c146825d0dfa17b477c8e4f1d963bcc2658e6f1c7e22a2737c19b099603ec0498e7700660b2c75995471dfe4c3c4da8e3fa66a4aec77b45ed8dfa0a2c891828d04ba17b438d8f751cca3b847a184cb26ee066c473927326fe26d444cc0fb01264c3c74880331f160b2caa38ec68bdb0a2c891828d04ba20ec44c83651c9238fc76c8ed31dba132c2af8e97227226dc4da92bd266a4d4c33d85530ab23b542f68ed100ae03ec73780b5059614dc06f513d83663b5a2f6c4cb0db600dc2f69447266e162c948865127c9226612e86fd288a49cc4da828d227a0a2c12e8f3b1e7e226472a918589be3ce289ec25d0dfa511493989b511ce4dfc47292f90d6e0a341459139061644f48c28e5d098e44d28c2c28b04ba066c26583b1210a0c94493513d851609743548e5d03360ec40498325005e08d289cce491db23b742658898a26b3d6c2658e5aa2533ccc25f8e66a237446c72d8f39097e3c8a88dd11b1ca6132478e511b8976135472a51118e4217c441251019dea01b479a50e7836a4e02871c71b0f45437e4248847041e11bc37d86d28dbf1b7c2d2851508fd429e38187051de5421679d8f25097e397282ac6db0db23caa829d3bb25753f5e37b9814972b054ca75815895032224a4d4a7f884e076a4ebc5d30e1a20124e2c33313a526b61a5905e930b1c149684925885e1984a1b49238896218a440c685089207b23d7c0370dc2511a3d4c34d2e1517b601b82710e064e148b944ef80e2011ca10406780ce13bc81740038e8e000a276c5ed28a1000e25b873f104e1c5400180190022005c27680550096248cc0d825727da2494ae387af0f520abc93d875d2fd22202491c27b000613b402a804b104e20ac02b80110e2a184c3da892306b612dc492849f0b8212cc0e1881717262e54c0e982909b641541988fee924b24944c29223098a48d24c2c4c909b64862492d0432076130481749239246410c0d58fcc924706cc0d3911a8c275a34132825f1fdd13b600180110e2a12dc3da92d305cf0b9c90c91f9099a488a0b4c5a9198d000e00181690f6a13b2277d1f909aa488a276c4ed2042410c266903a89db13b426d84d5240113b690484d1246905a6413873f04f6000c0b484b72682126433284ed2086492c91192ef0b8246ec89e826503360d943d884ef0ada26141ca9185006a47aa276c4b704f6000c0b484ed09b6) (ReplayFast.packedGroup 6 0x89c72784b7020a166c37e800100c60c9413e8e5d0586270c4df89d1136e1cb413387d51ca20d3473140af841e0a2472986fb044e393c10490df0e3a398431e84710c6e2124321933f1cca1bf40008063064a12dc02b827d1cba02bc72b957f0586397c4e189c10e9a4be44c887b91cc63b9c0b38e511c8e099c1b383b10356396a161d0df0e3a398408e851100020cac159957f2836397a144c28909ae12dc26982c31cb50d4e3d98e5e858700048ac4289800209f471f8e5d096e456213ec20f0dde00c213bcf731e4a3dd475f87b9138908fe01b93a4844f212442384712fed000613b828900010896029827c84434d24adb419d897a483a084ce57015f136472d40ab8dae1b647bd8f532afe3d02000c0ab033a000405787471df204247ba822700ae0c2c11282211d7d089e0848f25061600dc12e8f7527ce239c9bf805f044a3afc0d38e3f01250896aa388348443069c4d989eb1ee60c94a8c41098c7a042410786371092190c1108f2508de4cfc79d822509923d6a112c83904423c9486f871b1ee218f4084820f0c6e2124321846f267e3cec409828b04ba211c421822506a6170c3fa42259eb6157c752805f1d7e50d445481c726210886084828b08ee00dc11382211eb6555445592bd047e3dbc370822520d6551c75f423f9092210c166878b2a8e14449cc8ebe84430a2c23b8221044f12dc2e0908484433dcc01b825d044256dc7ad422180be0882112c03700be09741658e890a3a4cdc110c947115e5002084c05f0516097442388450d6e1bd437c82270df608947b78f731e4a00dc1108f3b210a1c44084944506c220942e88f5b03664d1a110cf251ee6017c12e8847108a17042f884b7104a0d8408494450e163dc43d68500821300dc47188e7257a4dfc90787af01263afc2cd818b270102be000828b0e8e3972018c849108e11c4b924001833a02ac145825d0806101c01882211c9e394c38286db015e3954084800100ca391498a838f1cca0d9c396828b1cca1b6c382825d108e210c4db89b5257a49cc9f5823f05b2150c2e888051cb61ee426988911cc6511c72386f90585150e03f86db05160ff431b93a326fa078407784b72a36004c01195df288e071c2cd955e86c71444111c04f05964dea084c28b015e3954382825d108e211408489b524e64ceca228e6506c24442084c6db0e0a097439640af85160974ab586db097a01b44fb8e6508ce1c141048e3d02ba20ec42289b7136a26ec95e9273266a0904a2284a705b20d841b185d10cf61b24730855f0ab21e4c72293f100ee4df49e2858d1c8602bc01e889b288e4cdc3289599131e042490787ba844300c40ce80ab04ba088411180370db60a160d68bf88447132c0308ef126ca3cbc35484cb00c21c0c42289b524e64cd41209445094e0b641b085d10d923ca42af8e9d00ee4df407d8e7e844300c40ce80ab04ba083c1108ef100be088c9b284df1e45088e78e8847108a3cbc04285f10e42170436a8825096e4c92110c19d0156097436d84d704420a1411192bd136e1cc488f90a7262a3c02111c25d033a088426b86db0a864dfc4dd911f0445150e12e819d0442088c02f828d835a0baa142c4d70db61c0439889b7136a4af493993e704473bfcadb8ef68443135c36d803704ba212442388430df20a143808731136e26d44dd92bd24e64dfc9f1933727ce166c28887f5044608841a9878b1d663bec0d386ab012639dc02d937b1d310a1637c84d70db6212432188470c7a18dc421820f051a11c4369933f0dfa1cc44db89bb257a4dfc9f182850587166c1a987f4851b135c36d80371de6447c4dd937f051a3ce2142cf011d8e017c0d382ea810b2124321863d0c6e3cbc78e8471267d00c60ce80850a8600cc01885c30e6500ce39488388063132c030825d00623bdc75982c3286900c62ae84cb00c2437c12e80310aa2132c0198ebd1d760a14763871b0aa63b0a018c55d0996437c02b873d006600c475e82cb0a6e0a149bd8ec71d2a1c6c2af8ec28e7b132c03085508e67127c37d80570e520a2c24e81050b0213fa2aec1b3034e3af2018c031006639aa2a8d3850d51150e042828b033a02ac727806d0516437c37e872904ba0ff431e84030c6e396c26382851cca1c6c730855f0d5239144da807724e64cd412084a705b217449be95e303c24c4401181c71072015caba408585161ca404285511ca9021686f8843010a157479e82cd2aa21ecc2a18f3501fa3a022aec7290aa31bec23788490c8618f431b820f267e20da042c25d033a02ac39e90df0e3a18f437d820f08de18dc4248643267e01fc36b86fd0aa2157407d8e77010a040477a45518dae437c37e8f011f0e3d9c02f84df276a26144dd82dd26fe3ab42a880fb1d8e1ccc748473d8dae09740ce90df0dfa02ac779855d1e861c6c79f873d136a26ec939937f10823a7c03b8f390aa203ec75c8e810e670b2c05a87328e7b437c37e90f48abb4e4c9f3428d89be55520cec0ab051609747288eef033a3c1c2ae8f0921be1c7478987171e1e01fc02b846f041e1cf44da89bb24e64dfc4208e9b1e1a154475a810b005a02d4146473da1be1c5c78786fd0d521374785957f21ea3c422aec19d1e0e437c2ae873d1e1d15760ce8f0721be1bf41458e511dde017c055825d0996157478586a9136a49cc120855505b2))) (q (ReplayFast.packedGroup 6 0x4262d3851d1c05031672983991cc616940cf8e49071620d2004c19d0f6a02ac000804900121be4773828f046209dc08486db0dca3ad41338eb30f664a341658ec11d8639acade803d0189042600080ab0f6a067402480091dce0a3c13b87031e0e04241338ef1251a126c79495bd136a4cd495d855f1da2120474e46e5800202ac3da819d00123b9c14782770e06277a13bd6b91e4a3afc2d38276875f06ac2e9891513c909de78783fd0c7a100c31b8f7708ca1a8434b845d1be10026024819d0f6a02ac000884707fa18dc42284070c8217140048f251ee61b943b68f0f11323b644c683591d7e09dc11982d303564ab419986b712864c6c2e8882525f20d8410183ae931b01c4000894b836a5e2a44ccf0f0b4a067c38887091df24a347b8476d8dca02ac1448ebf05a6250c96c898d1db217549cd4009833a190431b85c5009202ac000870320aa0024795889925763b7c4478009033a02ac38186410c6e171482a8f2b11324aec76f804900023c541338eff07161ecc9468f7b09361db47c248998156252c4a792bd13760b4c76282891e2a099c77f87b3251a3decade8f84851300044014009a0aa1c0c0ce80ab20a600240ce90550c8218dc2e2804900020ff420382891132271403889c71dde028c0da835903be3acc11683330596318c0e78e76938f01c402480010c860ff431b840704ce3c1c3d98f11014606d41ac8eb503be08b4165854f1cfa14740e78c96938b3b2c1338ece91331c0c024819d0156000444c898d10062774758498d809200044474899911e3b42144c5a50b523b447788eb704ce06d41128f068013067482a870301560004039828900124aec4a68997113216942d48f2f1d6e1ee44eb836106d25a0478386b70e15226602480ab000226346b24009833a41541448073009202ac0008899111e3b8476885a5001226360c580a28013174c00489e49133415414487b510691db682a8049015600041fe84072b7a157c3a689b7137e22640da8359046608b435b82b3059626343b68e690a3a3a7244cc403080e0e4474b82ef2bb90a26381819d01560004391838b11324aec946898d0511226638180ab2775067e0cf8d64833b1ed40ce88990f9220e23a1d0bd0e8522a64b093de91331ed47ad88990db63c8a44cc899136e4af445449b3a4e621244238845150e339c36987230e363bc4794879724a522a605580011e463d8c37c8ee71d7a010499b855d8002190c31e86370c821ecc2ae48998e0622ba0cec19d0f6a127c7ad8f670e0620a47b18f231eb602ac44c88a913663af472d80ab000218dc42186411dce0d2c9eb85c51ec6270c1348ef7060223f24e1cce519be1f4466149b39e4602ac00086370c82012414785c51ec622a475e93ef069606ecbb548a98db622a244ccf231eb61b6c05580010c6e190427e828f0b8a3d8c40188a91d79200e024834b03765c440ab419d8f6a127c40188991eb6067427e49479eee2134463c7b31edd22be055872a9153200490748998e1a1ed40558f5b1e461b6c44c8ed7277626ba44ccf230f6a3d6c401819d1cb600dc36d80ab000222a444c93370f661eb495e8f5d1ebe26dcade48a98c7a127c3fb86410be61c34422917319ce33844da87ff24e62624665837f1ded226600086430c7a18dc32082691dee3df43d986b70abb3d74164855c90071fdc3ddc7b5106d1d0e3a18cda8f5f1564496479399ce161467d474399ae221466c473d8f5a3ca2399c06d13ed06760248f230db61c3405586370c820a3c2e28f630e5626dc4da92bd266a06744d78ebd1dae0d2c873470b80a64c7236acf1104e2397a142c271006e0a12359c2691dfd170e13293e68abb147474342919e663db49ed8f8e815f1cec36940ab815e12dc148811d015615742e184c5097e3c7a2e1ce570972394a2aec7b50ab902ae05784b705220474055855d1caa3c7426887b51e690a462ae86b321be1c5438c800100c60c9425b8105015e02ac31e8403080e19042e1829102920e3c2f986d50e1639942648f668e171c2c72d8e511c9e174c0d8836717bd1c2e2648f0d1dee06b44f546d59caa3d0c79c8ef31e1206bc4f546b38aba17c400086430c6e1ecc30a854e8be3000432186370a920b542a345c38c6e19043f685c88abb157405780ab1cba3cec26491348abb02ac057855d1caa131c72d455d899646122a8c16702390b0e3da8f3a815f02bc038806f0c7a100c0f842899dba157c74b40af809212dc00080a6815712dc00080ab22b202ba0b3c0010c8618dcabd83950a9902ae055827d05123c9431e8471041e18dc42486430df64cfc7ba82271df2000425b8105023a018c7ad82c302ce3dca161c32500023b9c1a68ebf1e1e06a44f54167864a19043e4941506963c3c04689ea81570a2425b84dd09be02ac161827104d2059c9cf8ef082cf11c424f80011092190c31e8637041e015c19586fb00c6437c08e81050566089c99f83250e3a14442cd8ed31dde3c0477e816728363bfc4e187b928050b0e79190df0e3a3d7c86f86fd0e5a0474288800106560acc4db89bf283600041618543aaf63d3a161d57f1eb902ae144849f096e1b5c0558f1f02131ecc79340ab8002018c08287ed015502be144827d096e000472e8e5300c6041405786d90fda398a057c27d1cba042405786b30512394c86f820f0df6) (q (ReplayFast.packedGroup 6 0x9da166c04900de13dc053428580123c7c05780010c7a100c2a985551e523a748908ef104ce09a47838e5300925e3c29741098f463ca2057c009015e17c44248843021209dc7934109801202bc78f85f101560004421810919ca33743b38519196e0b2c73f410982120ed20cec5531e51042637780ab0002083c14240af801217c405580011092211c107819d059a1bbc05785150dca3372057c2cd0dde042408b80090156000410780af2d72211c42187f5104e20b41928f4b1eaa3c2c2d383ae815f045c42488470c6e19042e68f530d9216b454780ae859b06740848041022e00242f880ab000218dc32082cd0df217341a9870309de45d47a944efa74a4a9487c43539e9a3dcc28a85ad19d10b360ce8109008200242f8849f0156000416482cd1e9a145427b8cdc859b1b84381872f136e4af49d284f91d09067600485f11092210c0ce8f4f04ef1bd413b42859092211c1a9419d8212045c004849f015600044248847041e5ae414286f9059a13bc2d38cdf151e0672277c849108e3d6c1a9c7370e8a2a1c36942cd8002190c31e86370c821c0c44891771eba0b5474342858212045cb5c8009093e02ac00082850e5213dc66f85a70b5a3d8a142c109022e5ae400485f1093e02ac00082cd050a16b466f8a8f09ee13bc0008849108e083c16a86f5015e3a22166c11700020ff431b80c10a2e078c6748c270b5a04a40908f73198a2e641e9835284ef0b343c54109800218dc32081091dce171413b428580023dec16a8e8e84ef00040848053001217c424f80ab050a09dc3598e850e6613ec66e851d29be3d3a399c0011dce3d4c02980ab1092211c10786ef0e663d3c28e86e50d911cce00094de8dcb2a2c05746b38002002416a86b31e9d1b2666f85a51e951ace00485f1093e02ac000884305920b2c37784fb19ca33743b38cb684ef0a140848053001217c400082771d0a0b2c11690b506eb05040704277850a002408483751e9e147413b45ed8e8a13da27cc03d0bd90dd6000957c850b042413b85150a2e0dd414244ef8dde00044248847041e3dec27786d30e26154c7bc44ef951e16947ae437580021bbc1648e8b0f4a154c74642858a2e145400080ab06ea0ed466f847b08fa13bc1428e89277a55aa142c00105aa3c447b782851cbd13be000863d080613bc0f643b58012127c27b43b1859642d21bac0011dce002424f80ab10861c2c1a586f51ef6270c40184fa86a73c540008a8b1092211c2018407041e1bbc36987190e2a0e3c77f8f8b06ce333213bc001001217c454580ab19ba127c4248847041e13dc37780ae821300242f8849f0156000475d81a919ba5ae40848ce91d7a13e42d2828f1d8906a600085150a2e3b0416a8e6a82133af4004849f015600041fe8843080e083cb5c81090df21bbcb708ec509ee270a084c49f1092211c31e8641021217cc76385d3152a33840ced49d0da5042675d8849108e154c761871b0da62a1c062c7452bc900260558001108e210c422819d0012031438181090df23b9cb5c87f5064a0d340d486db06ea4cac44889b513723ad47239273266a4be402492bb1d6209dc763838b1d6601b4121824126a60d8416c85d10d923b0c3cb87930bfe33ca13bc70325763ac4038849f08d22124423863d108a19043fb85d30e6617cc54a8cf715223acc9a680a31d86062c3c787fb076106a608486f9108e210c0ce80011dce5ae43fa834d0156002475b8f0703560c9406287030f663c9c9da89b925f20ed422e8f32821303143818009033a1ed424f80ab0002211c31b8843108a190410785c520aa06a47958731136a26e499a92f925763b4408485a91d6e263427e8e53138625f4ab0832506963cbc2e886031e0e26cc1d886b722d1042679586410c6e1714055800107fa101c66f84fd0092263475b888f02123c1a0d4c19d0c8218dc2e280c50e0600243da849f015600041ba81c304ee337c27e8049051206a44e489b511224cd495d888f1d6106a638181a884ef16942d38e6305123b120e1c7b5107106a64488ec4818b00240ce87b5093e02ac000863d0c6e190479280c50b8a3dcc2d28cdf09fa1db40d4898d0bea3b642ea8cee83533c3c7b983fd080e3afc084c3590666331a062c7b5033a000442388430df23b9cb5c87f5069a09da004c19d0f6a127c0558001108e210c00484fd018a3c9472e806102121be477396b91d7e1fd496f81a90b4e0d340e189e51e1e3dd4132838b1df104263da80c51e4a00240ce849f09fa02ac31b88430c8217147b985a5128e383a062c703001206740558001018a394c1348ef10f5a1ecc7948f272b7a26d499a897d25763cbc1c58ed0818b031438187b5033a127c00484fd0002211c421810906a61aae37c8ee709370d34b5c87f486a71ecc0ce870300120d4c7bd958b1cbd0d4e0ce86410c6e17143da8009093e13f4381835309361acc731449b8156210c2d28e0f109a562c7334353833a190431b85c50f6a127c27e80ab10861eb41a98e630b4a383c240d6fd1ccd0d4e05583531f0a56f44db92bd0d56157c74794491d550d4e381958a821339443d986d50212562c78a41098156000432186370df23b9c16496b91d6a153c0848e7c818b1c0c3da819d093e002427e80ab0002190c31b827104ce394c72783530f66031437c8ee705925ae4723854f1c86) (ReplayFast.packedGroup 6 0x2163d6800480670014019873d00660014042828c851f01c4abc428d80120a340ce87ad1cc102160198005010a0024146c7ad1e7d021601980050002021429787ad1f0a0a3c77e870505190a3ea1383811f0e1c04146d58b1ebd0886134805f1309021601980050f5a3c4c13884711ebe02ac0008849108e083c04286f91dce1b4c76186fd261102167af82211f0900ce0028291051a126c37f820b059a0d8c95e803304161b5c00480ab041e1204138872f136a26ec939937f051e3cac37c8227010a170c778428f8dae02ac01b84f92b020a3c7b186f90ab90a3e05580372b02144413881b311265554175805b051e3a3c1118eaa851f000410786f91dce0a3a240c0011e0e3c3478a88931dce3ad2019c00505221f2401943638dfe1b5c0559366859b082c36b80ab26ce394c10586d70ebe02ac00092bd139e13e472182cb0592417c37c8e5b064a398c2d284810fa50a46146849b0dfe082c36b80ab000213bc4db89b5257a49cc29782cd0522394c73184f9241e390c1b18e46852314bc95e820b0dae02ac000829110823bc477f84f9241e39dc7598363859626b2148c20b0f1a4af41b1852f0dae02ac00085130aaa09a414893d08aab3bc474c84f900f64df473b43638dae02ac204840305b20bf49e88ef109f200dc73b83632b01144e36b8eff0a260b649e8452f8002211c42186aa8a273cac75584f900f64df47474291a57a210c42287c9052221343cb8cfc89df082c36b88ae851b126c37f820b0dae00240558f1d1caa0a3440080ab000213e474082cb0f52417c7a0834b241e3ae2146c0370dfe1b5c0558f0904e245cc4db89bb257a4dfc27c95811d0214441118e9f00b60a3224dc20b0dae00240558001033a3c7479c95bd136e4af44e784f911263a0475c82cb1dce417c7a083250b4a1f4c4268f4686eb0124000863d080658ec053834780e207c20cec00103390b36000863d0c821c94a13808104f20e042fb92c2851f089c759420b8012082c3d98f3c841709f446387ad00021ecc7938f790dfe067472f803704163c9c05580011eba08347bd8ee711223b02106d3132741082e3d98001033a397c01b80ab1092211c10786d504d23bec392942710fe558c1b083811db63dec0078f5d0bae1d5a0cec4eb22b100162f8800504ee3d3a002c19d1e3e002479a827d1e9a1b6c05580051ea20dd4ade4005833a002479a827d1e9a001478583471e3e1b6c05583750d5100160048f3504fa3d341478f53033a0acc78f8e410156000441d82cd1dea509c040836107023d5400291491ea1001638087b90db6119c3a695bd210626dc4da886d10d626fc95e93f127d6506c3b5820b000a083440285130a36213c9289446859b002479a819d1e3e09f47a686db01560b341bac9b7257a13e42aa42cd8e0a1caa147c0091e6a09f47a684711e3e000442488471086083c37c8ee7044e1b4c75d86fd09363bd4785826711223d2a0cecf1f00123cd413e8f4d0db617c4055800107fa101c107819d1d0a0b347a784f9257a26dc1478f530df23b9c3bd93e9044e5bc477a956d1cad0d1e13882671cae4a3477a42cd9092210cbeb428f9e3e147414787c91e3e18dc42186411e9617142d28e1e851f21347ac419d80123cd413e8f4d1e3e02ac000804f20be08c419286f91ea606741a580af1d7506760048f3504fa3d34000804f04621be416a8f4f0be20dd47a98f1f0c6e210c3208f4b0b8a16946748cbb0ece33c2057c6db241e274c95e86b126cd00260558001001217c4057819d068e14bc7a687030db60a3c7a98277059a13bc742905f06ea0d2c43c8eba86eb0004027823120be0ff42038f0b2dc209c472b8375076113be00485f1033a0d1c2978f4d04ee3d3c38180ab0db6200427c42cd8566067400483470a5e3d3436d80ab1e9e0b347a8874d059613ba166c34700120b342aac2cb1d090b361a380090a5e3d34057849f0002212442286b31dea09a472b82cd01e63a82147c6db0156000442488450df209dc1648f4f1d0a147427c894113821554159941b1ea21acc77a826904ce0a3a2aac6f9000208c43bd80491e1609c472b428f9cae0a3c785452f801217c413b86ef068e0674004849f015600044248847041e3d3c29786d30e2a1c647aa91010aaa185474245558dc213e449e9335279a3d2a297c34700123d3c3d58f510e9a067437086ef0156000400c82db05660b24277ce850a3a4ae427c4347868e1eac2778347015e00242f8849f0002212442286b30a5e155436482231cee09a41668e428d93000420484031d3239a413382cb1d36417cb5580e08a5f3a2402782cb26f6155475244ef868e06740558849108a155429786b309de3dbc7528ef90dc213e417a806d127a4cd43d1871b1eea4f347ad44ef833a02ac27746b385e21c7c3d1452f80120ed62f88276868f067400485f1015600044248843041e154c1a38f7905aa1bd43c58e8d0a2e0ed47b884ef8e064e2a1dac84706a61cdc3b943538e8a2c821a3c553033a02ac3708515068e398401b9337257a26dc1a986ef00020b2407e8e8c86a73dc4381938c868f154c321863d0c6e19041a392ed06a63dc21a3c0011092211c10786ef0526155475483012bd21ce41a343538e52002424f800105990a1616583b1045a4a14070419d80123c7c0ce82850f563c9213bc8491086)))) (q (q (ReplayFast.packedGroup 6 0x10401b8041001a00247858f4b000a437c37e800100c60c94055863d0806101c32080331e9a09f438a87191e6a3d542f9838f2202067c4f283af1daa06cc75d95891cad00ce020800d00123c2c7a5800521be02ac00080331dce3aec0d580491ea21c7438f871b1e6a44044f28f54809300340208f4b00123c2c00080331dce3aec0d5800500c60c9405583952af63a147a795bd136e22fc0e7812e806701040068f4b000a437c0008063064a02ac7a986d900663d4402495bd0a85012600680410156001486f800100c60c947a58f530db20ff4004840706b21ca478586fd136e26d44e793350faa1ee47aa87210e463cd477a9101033e099c12193531daa0d842e8958909fe1542004c0410002001403186fb0c6e19041a6870b0b920022019c71d0e3e1c6c79a910100663d52020c05b0002001403180490fda010202dc0490002001403187ed02090126000800503861bec38586370c82172408280418b021d6a01bc59b001100ce3dc93cd26ba1f52006c0370ada001486f8551001a13cc13e87131caa154c730400d8066000400280630ada059c3ad855121be0ff431e8403080e003427f977f260a2054409978b2f1a01bc0f84033800a15b40b3875b0002018c37d846f1092190c31e8637041e00ca01bc56d000a437c00080630df611bc42486430c7a18dc10780830aa2059c39c875b09fe00ce006933f2609003600286fb00ae000431b86412add00260b3875a800b00142b6800d0106002413e80330a024e7a019c033001209f400680050ada17c407b80fd1d4a088c744403380660034002856d0be202ac0008849108a1b5c01b8ef104d255b411089b505b249cc02085191cfe0b2411186b71d3a21040844041801209f40068083000a15b42f880ab0002140466e4037800a00cc006856d0be202ac28a823f257a26dcab6803704e23bbc297820a806f02ac0068033000a4d2411f4033833a00140198f270a2e3a2c006856d0be203dc1118ea680670034041800904fa00142b68501001209f400680050ada17c4055800119ba09dc7b78269273e3bea004c0050ada17c4004803304ee3cf2019c0091e3a00cc79d80050ada003404184fb0be202ac0008849108a145411f8cdd257a09a44db8ef30d6656f479f4033801a002478e8037000a15b42f880ab041e1bbc0198f3d0dc2145499b894113820124159941b00823cfa024c0091e3a00140198f3d0a2a003401b80ab0dc24cdc49e92730dde119c0008849108e083c9ea82db00321b4c38a871900b63d0c7798f410b860d3478440419092211c38983530da500ce004827d1e3a1bbc002856d0be202ac0008849108e211410782d50f4a3a0479f85171e8e0d4c36987150e7238247a1400d801a002413e8e5505260acc78e86ef000a15b42f880ab000209dc1648f3d1d021b8428a84f912822704a0d87ab1e7d00360028009001a395401980ff1d0100ce02480050ada17c4000863705090036002856d0be20034019804104ee397a020c08502d2067413c8e8b041e211c42484711ef21c7436986f91ef61b6c03a8049000a15b42f880ab000245241d882cb1df608b40708041064a050405781a884f302140b4819d0db600148b892bd136e01d4055872b0e0a09e477d419d800a15b41da416988e22124423820f1e4e3ca437a871d0da50216002856d0be2021413b8f26810b02ac37f80050db61cac4db92bd22e201d402484710ada17c4000820f04ee0ff431b8e8b010a155c7534033801a00142b685f104ee3dba006c471000a15b42f88849108e18dc320820f006606740b48f251ee2145438e86d30df23dcc7ad85c50b4a3d6c2b6863d0c6e1a7c0064169851a3ca41078847109211c438e86d30df23cac36b80750156000431b86411e4617149468ef10e0a1cac4dc92d905123c1c13389e31da2252c78383fd080e3adcb70833302d10a2600280ab05123adc34a85a9034a1862146c28d00ea09e610782270df20004a13872525862754000863d0c8209e4876428d851a00142b685f101f203fc75482231d190a3600285150dae11c42b685f11092211c107871d0da61be4020820b9dfe18dc42186410b8a3bdc2d28e1f109a3c12020c20f108e2124238871d0da61be43828041073220e2020c20f108e2124238871d0da61be400280ab0082200499740418156010440080ab000211fc2cd820b0b4a3b14401848084173c341448ebc833b00cc2388005015600044248847041e39747308e530e3a1b4c37c8e63033a4e344db92bd0dbe396a0cece5d0e0a393c0409148810b02d49b080a3005a04d40ef4033800a1e343af856d0f6d003634a8e1c800b00240028033001a021479d819d1cb9021613e8e5509ea0dd2006c033000a002400682c280b71bf438987150e323cfc7a18ef30e9a1ee410489aa801b00cc13e800d00b63c3c1328ef904fa00041bb82ef01ea3a9202dc005041609f401980851ee21d3479286e1000214bc7b98f5b2b6e16944a08943138227447bb884d0ed21dac3e9851d05660c9482f8e88801b00cc13e8f25000a082c000800d0a5e3dcc7928637108619047ad85c50b4a33c44268f76801b00dc370827d01560004787805b1df2017c7ad9555001a22ac7b992bd0df23b9c27c82d30592418202dc27d1e1e02ac000820f06ee089c17786f91d4a3dcc02d800d1eb5) (q (ReplayFast.packedGroup 6 0xe9c2a18b308aa3009c5b683638d160d8a1f2cb5106ea2d9c3e88653043251ec1f282cc8a8702ac54d437586ea4a8c36586c50d7a1b3c2a193872c09150e00c80270566037c29ec77f295514be23884750d125ec2279c66f086a52aca5884f28a2710cc3c0885a89f310cca2c44f5a95613ce3c095ae89df19bc01395ae89370b54bf7900c890f1e04a78448189022d9c1838ac506122b6c20c8219061e0c34a598a9b15622d0cb6580c70cb252e2240c30d1562031c1838ac50542196c1848adb083208640e888d103ae0ae410b830f15350c2621182c28433121c53780210432120400c80a3146a045c24d866d061207f458843098032009c21381db0612037a240c481090e29ba240c219146a045c23f81a1090112de00c802729664e1c06f449b843228d408b81fd03be109c5884487843207cc51a4481843228d45a8812315b6068c0fe81a516220f34805447f88de11d4bcc43b5886a078a1d9c4572a650ec62178358875f0c6422895a285ab401c26584d7238908ce56d8af10d8a1af40108019060e0c341878ac5259e2ac411a8a9b042e08e48a84219822e0864ac894ff2f2108660068b3101562a6c0c581170d7a00642378475004e0b542e385cb2a164b1431887ed14de49e456d8233039e2bc41ce837516220f5c06e908120fa419c10c931a86eb1164bc842d596ce003459880ab022e1af4367802716a2194c16a81c102ea2bc416d87c90fea0b9c58897912bfa10ecae08631290a2db41b1d5a106a7115caf142e7889253aa16dc2d5001a5b1c59842d587ae2c441e48af108760f4c56d8399001a2cc4238846f0e8a13f40dc82cd278e2db2166c41b116e525a164c6770ae22692161c44929a90a4652f8b21019a2a9a146c7ad01c50a262289688850b1fdc13ec679150109e628e85ad03a109de96d869a833f067c52c866f162e20f43368afd0cd22c0c0428b110c8e18c423884750afa5e8c33b85052f622c242ff858b04ee1a6c4ce8f69125909de0108027110a2c7ca83822381de4cb2105c00d018a2bda0cfc08503f22c4207ac0f301ea3e920b4cfb501f6415a042c19f0d4a1614006816915ee16142c18b2104162a9c0fb8a5f2546198c59b80852c56221c59d420ba59a07dc52f419f8d4a160c00c8027044203720cec7f51071064e28297e682d30084013830701de56d202dc6810be90036006805b096e008400c830f014d059e2248f80801b067c0b3846f001a2c44302860b0c222c245818a1f2a8a07e452c400d801a067c0b4819f001a064c02d84b708e2008400c84750bea05dc05241938d0205a62508b08801b05a43da819f02ce016c25b847100420064237800d23ee029c052825d03160a54145827f0416458c8d18193220606d4895937706ca504a006c05b096e008400c80a500b612dc0108019001a0974053400d88e2059c269800d033a45b2006c47102ce134c11191d300b612dc00c800d013e46aa111c05b096e008400c81ab87b2029a006c0430dd2059c0cf805b08e2003446e88df25f24b9c0d584870a2211c40b384d300b612dc0108019004e029c11192250a3a426c18580de84471ecc0b441ab8316134c2d383b3221e0d940da9132801b010c374847102ce134c0b4805b26620034979821f0566443c91383250356426c10e87b3244906ae0b486bd00321b3c01380df01b614f40a194ab0fe905a60b3847102d206ac25d84d3099a484a0cfc05b096e008400c80a700b60a540b3805b08de067c14c8223097608fe263920c844711c423791f909a648a2110c6850437198c350419f833e059c22e87b5041711bc10584bb098e472a105c47108de474c26991c4833f059c02d8471033e12ec26984cd24260a640b3819f09a611c425d84cd242611bc173821b08ba473a0cfc47108de0b9c0b3805b0356082c10d845d033d086e00c802100b612dc0b3847108de02a49f7882d105617e42e586a5015d082e14c81ab88e211bc0d591f709b247ca0d5c4c7098247f20cfc47108de60c426091c482cf11bc0cf81ab02ce05a63a38168835705a43a3821b035643a40cf87ad0415086e0cf84bd08de06ac87087ad0abe481a105c55f2485070e2299532835700840b48027043506a631881de833f11c402d8169033e09fc8d4419f88e205a402d819f052a47420cfc47108de47d40ce916b0dd205a412e805b096e008400c80a50532486c3829223031611743968193136a443493981b526ee44c20cec1690516016a0b4c019004212dc053805a82cf059c8fd84bd245d059e26184b9240504bebed84c909be13548fb40fd8976131c80c40af96962d743008b5080b711bc05780fd099212ec02d84c70f6a4062084c4d3204d03f6057805b01fa11c423784df09aa1ed48fb40fd88e211bc057805b2026134c3da9026815f02bc07e846f08e21ed4bed40fd88e211bcbef903d0f6a02be238846f015e405c81284b9206102be238846f015e131426891f4815f11c423791fb097e484202dc05b08e211bc05740f789ae5aa2057c0af2026130480a40af899a12ec811405b89aa016a055c47108de1d2c05084fc81272354acc4085908a1a0c949405b88e211bc26d84c923e501262c095e480834d5c077403780ba00d40cd826b012500ce0dc9686801b0cbc01f821f13961b8c8fb84f1244900260259276800b010ca234001800a) (ReplayFast.packedGroup 6 0x3bac28c825d2d2e097c782970500e61ec424182b68a333c640008eeb07fa101c28c8f0504fe027c0238ec906aa4baa28cc4730a321ed47bb45199e32000477586dd0e0a1cc44db89b525ca49cc46193771d923b8c277c04700e206d405244739e32000427785192d2e3ddc41b800b1eb2212442385531e0a0844b82928d0e461b4c74984731f121bcc37f95571e65154e0008eeb0dba1c1439889b7136a4b9493988c326ee3b24771810b00e217040da88e11e8d146600584ef1e3200047758849108e0ff431b8843080e190414c85191e0a097c542852f1f221c5436986eb2fa21bb47c785c5138514be20184070fee0e3c9994519ae0a1ec423944ef9eb213bc79984cd1ed913be7ac84ef0532012c7b684c109ca3d1a277cf7709b23db223ac0011dd611d478c969704d6097c7338f0500e6011c8be447584ba000477584751cce09bc1308f771e0a12c431e840303d911d60dd80ac856f3ccc7c180011dd6102432183fd0c6e3a4c16b854f056e46d2239cf831eb2000477584090c860ff431b854d1d260b5c28c82b71a4d043e087929507ee077a237c58f0b890d8e20283fb06a90af610b82bc84635f2c6f88df70c062fba10cc141291902ae0dc8836810b113c0ba83bb24e9002e04280ab0406002a0cfc97112b1002e118819f0b4a002c1b184ee833f08c4005821908de11d41b18b1f010a067c05592852a1619e42bc8acd160614bc3248b090bfe162c34d899f04b627a4a4b8b17058753fc08b82918b661f24a8f42338cfa20fc2c586490d3626744fa897910e221bc2ed83e90f5d08c60058a5903f2169210cc5a500165e8a062c4330f024c8a020c9f5289900ae2ec8f90804f1d7ca55402188420742006c68b2641002e186800b001a021405581ff0d55006644294a8801708cc005808501560d8c006829080170b0c0068019004203142c080a50cda0d8c02084270d7a00ac0138473060e0c3c10c800b0462154c7f283cd02ae077a2a9c55d150d11ce3da80c4858701040068019004e037c213802b00320b0c0ab8a7e88e359dc130826f2381010633492b100824a4c00686cb0042009c18382b1084e112434498032d36072e0e5840a8433283c520946b1425003618786c50042003412b976727d9003600683c12b2a0fe49c1400dab660d8c04280ab0d8a1b3c41283d708e6086400684710a8f1d1441b4473ab220f5c1b186c50d9e56cc4128449018a1af4a7587b52e7d11c60fc8a5e8417112c43e40c5818a082a148c1ff0be1082e00680850156082c010847308de07e452f866d084e15240ff96b503be0c1c224969b036e2892105c0850156031434f80c508e2008400c846f0416154c90a91ff0522029c2a3429185220a64237820b0aa647fc2389215018a151e81a84bf0a8d154e3d88291818a1b2c35e802b0042006401385ed0f160c3c183823329be037c053800b000e154c54382910d6517b610580c508e211bc90a91ff246e12f42a3cb21154e006401380df2249082e105875f0f6e1d7c0628085015611c400c8475004e037c2a38233302e53c4a5788270c622c9c358454780321af41878231000e008406280a7010a02ac1b186150a8e003430c4547860e4c2c024d03b04c246ca020c085015611c4237800d008201242f686cb10861af43c5869f154e2cdc59087671e9d012604280ab0082003431b846f08e6151c02488451676210c30c8b370c9a1d7c553841f10aa279c4fa944d060e2aea024c7b10091010602086e28dcb11143cb80e928851b8e238820b001a210c422808501561b9430c86e28dcb1ed401080192aba0c3c05183fd080651b2371ceaf1e8e157c7c440418d961af436286cf004e0c1c02046df8986137480946d58ca6162c0918f7e8d93113c0f646b3a0ee098c850461595162a7c3b38a7a8417082c2d2c0850155082e10187ad0c2a082a277c4ef0b491ac60068291213d1aae0fc8a088d5359bcba6469f8ae215d4590461586c6185230ccb37110a2cea30ac6cb0d8a0c1c3d145f194762214520455d88e211bc04690210aba40ba2d2c5a516e6222c58f45a59112221458b455d897a412a2abc44b2975154e238846f0aa654a425e8555899640522a9c47108de47cc07b921289df10d49c384ee8aa3256c4d14387870e60aa2a1c88b2ce113bea5884ee896f115ca8a4481894211e48f9447f8f6a3f921b1c02706c50dd6074973683eb52bcba640ab81562c442408a6f03ea08ce25b92a283eb07d40558b11090229bc00c8027061a08cca0680df29c108ce5b380ab16221204537842703ea4e0c9d68b510d7a1b3c56d87f50fa208ca0fac0210d8a02ac588848114de109ca298307259e2b1457881f515b628d435e8019061a0c3c55882351536028c0458239042e3f620fac0ab1622120453780af884e0b0a055c0af15b602ac1ba8a3503ea59bc53743e5889e05d493a437588b202ac057847f15b502ae22c80ab2f210b6e3f695ce81570dd45b380af15b6574c5a8865305b61164942863124f22bc421d8551001a2cc405595fd29090b6e22c82db16ce02bc56d83e508ff5404bc843e585b62d9c3e48a3503ea547c53742db8f9202bc56d845906ea5e44ae982db16a10dd60fe8a34815f1164bc881fd146a02bc10cc14308fd02be0fe8a3508b20dd45b3821916a2194c2978b5d0b1615447bf83e5015e))) (q (ReplayFast.packedGroup 6 0xa6c1b58cce808700d47bb80051e8e00dc021805990563e442e98f6c808700d47bb80051e8e00dc02180591f121c2402e895103220194782806d04820a5c422879719cd019631e8641096217d202ed353094e3c1403584b11dc5016600580351eee00dc42488470e260a5c542873f0da5010e01a8f77006e0a5c6704035800a3d1c234803700023bac103863d108a190436e8f6d098e00d47c480431f2217cc2e98e1500b233841e3878f0ff636ea02cc043000a3d1c7b68f910ba6131c320863d0be6000477583fd0c6e11d4131826f1d923c1473397051d26078c0e78c8e808700dc0008eeb0086098c1378f0504b2399a021c0351f1200147a38f6d006e131c38180011dd61b7441487311f1e26dc4da92e5266a561c95d855f1d923b8c75781b702160e0c03b88e103123c142e882592ac2399a01ac0051e8e3db42638703006e00047758847108a00d4782871f00860e0412c8829104a399c7c785d104de55849d589c88087002c4238849000a3d1c7b680351e0a4d3438f8211098e1ca401b83990c7a210c3208f910be6174c709882f0fd61f243ed86f71b22382c79985a30b4e51ec764831508ea36ec1e38ce0806b131c0008eeb0dba098c03680351f22556c9d593cc806b01b40008eeb04c6131c38186dd223e090c4da8361266a027a002c0011dd6001401a8f7704c6016201ac00508ea3b2401b80011dd60ff431b84070c821c5c4168f8f06ba0cd401a8f330b9a16b4569873f006100d60058ec900023bac7c78335080e0ff41ae8849108e18dc32086ed0da63db42e485a915a500167b6805d1f2218f420184070c8200d479980051dc617dc2eb90cb1e0a0e5c1b58dbb09a613547bb90c31ccd001601a805d1f22001497f8f76800b00047758f330dd2010c01b884710861c04269820d11224cac7c78ec9136e0d3c08581b7257a2524002804d0b365e1415b403580ba00dc03287250e2e3ddc039803509be0204733403580ba0194392871700e63c1401a819b1ccd01ce7c88f771e0a3b8c2eb836b0bce0934417406580ba3e440008eeb0c7a19040398f770dba0194aad89b524e6069c77185f7272a432c78241a780ba01cc03280370336399c01a887f1e0900d60008eeb1f223ddc36e955b006a26ec9bf805f2aed066e01b808180960a54054406580ba3e440398f770e0200dc31e864109be13647338f5900ea14fc278835f09663e247c18eaf0bee43d414189b51e0a49cc16e8065048101ce42488470dda4d5c969405d8c7a100cbdb4059a73e3c1201bc0011dd63c640398e6704d6016404082271eee1b740cd81a71e8e17047b68ee309be017401b958326fe3c144dd93730e621bfc1788f88834f0004775958d03663db20cdc0011dd6089c7bb86dd0102016478c80731cce09ac7c8870105024e7c7a384cb2b1a24140c5819b034e26d47718ec9266a042c4a295608503089c7c888311eee3c640008eeb00e6399c1358f05053a170c29788e309ae4b9479988c3049b47747644227844e20cc00582271f2201cc7338f191eda06cc0008eeb04d600d442488470dd6093436980310e323d1caa78f04849b089c7c880731cce3c647b681b30102000477582111e0a0d9c4f58ae3065e135476491dd1e65089e0058f1900023bac424884707fa101c38a873f104e000c3698f8f06ae0cc45674081844e09340408f472196100c20395690b8220da113c24d042202047a382271e32000477580731cce09ac01a86eb0dda3e3c79992f311be4b9cadb8f6c8103002c12682111092211c14c8f770e321b4c14080808533000477580731cce3c640d6958c849b0d8478c80011dd601cc733826b0806101c782838f071a170414c40599e32000477580731cce09ac201840700b20d841268f05071a01fc14ccf4713120d1c473424d8c7a100c03c81ee81033c640008eeb00e6399c13583fd080e1bac37697d11f1e44a41988cc280b33c640008eeb00e6399c1358849108e18f43208059010201f47a38ee303360a647c885fd06d217646678dbb049a44a426593570dda3dda14cc0811e8e399c0008eeb1092211c39193570e7e56347bb40598016016400f8f191092190c31e86371e0a0a647c884731e8e01fc99f8ee31eda1cfc41c86f706ca3ddc98c8f3288e70a647c88f051e32000477580731cce09ac42488450e2211cc473925312de0b6477180771d5e0b748718f8888e73c640008eeb00e6399c1a3d37f2aa63db214ccf0500b23c640008eeb00e6399c135933b11ce253c14c807f068e3d1a14ccf1900023bac0398e6704d63c1402c933b11ce253c1a382991e8d0d1e733897d1ed90a6631e840300f607c213fc00b0422212442384c709763ddc79987190dda1b4a04fc71b108e211441285d1094e131c0018f7680e73c640008eeb08e61464039809f1e0a09fc14c8f770e0a0d1c7b684d31e66012c27880a51f0643d44db89b525ca49cc46193771d9206d4771434784fe0a647bb851900ea3d1c2638f6c84ff18f4201827f00de0d1a13fc0731e32000477583fd0c6e101cab98553014d027e0398f1900023bac1fe8637080e5c1413f809f0aa73a4c0238ec906aa078c19781cf184101ce2398f1900023bac204864307fa18dc203825d08ea5a5c12f8ec906aa3c14197970500e61ec474984831f060b5c2a798251e6514662398f190002) (q (ReplayFast.packedGroup 6 0x80c535868514ca1afc00b95a5174a1a94530849d14b61cac23c800323f208fc90446d18fee10ec20a8459041e598c1c38a4d14d60e6c18a888b08be24d44fa891704fa0dc453a815d278d150e2a18459041e598c1c3820314d5150eacd8a750a861afc36887f507a620dc53888870a5a293c53286530f9210eca4283a10e8e290a2a1ca712b3629d44438a650a5a293c2a18a4d07a620ca2a1c43b07360b32296c211042a0f24aca44bf84062b5a230c3152e790ed63268542842719acb9841b1911622245b741a5908a115c94c41698cde0ed2051c5812bb502462248429253100a635f801700521b443888169070e084c3fa815701462e9418781b1284a02440d2871481230e1c00b802902d2084c0ab94250e221afc36887f501462e9418781b116a62b4c5468b2314ca024408f8fcb1f9a21347e483c58f661a920d2c123034a183c0468fc4834b08441078b33150a1f440d28fca83631afc00b93410052055c36887f50422083c50a8a371456288450587d10362289c23c901f234a09848b341b194421b1c00f865f0b064ba496984bf025228120d2d0f704c243ea051c017003e028c00b801f07aa590c05241a3834606940d781b11f79068e1e2900b03463f121e2c1ad034243fa109cba502d200a4a0486390d4a197436686c70d7e005c368821302a2171c2c183c484270e1c3528213281218f410a84270816530c363865d28fa1b44377882508c21eea23fc7672a490e1e0b486850a5a11fa033cba50d9a1b1c35f86d10d4a160c39583c5002e007c0528685070e086c3988061146e286c51e888700cd14b6331941102d2005c01486d128121a8c0ab927f0b32077c1fe84310a5a191223fc73108fe286a398c1fd03e629521c3c01f00521a141c3447f83ee28120b4c47f07921a940b487110d7e005c00f86d1174a029cad8865d0e621fd40df87b50d8e1b4441781770e32209223fc6a50e6605a41088017003e083c5d280a708fd1cce0b48711153a29f41108a4303ee1ccc54196b52b626004212865f151a29e44f98a8882d30f6438886bf0da21d1c41c98010fe903d607a81688e670f641eb8a828e63005c014865d0cc6056238cc71926591cbe32e947c8e571b1c00f858525a51c963ff86ea8e33007c01295a101dd1c560f98a4c897f1c5425f910b09a2440a25fc4bf098a441238acfc11f7e12e47e14713873a0e9c56f47118cc256c2384c211041e3f9414e8a428e0b24d499c4703908610d494c4701802e009406d940701bd1be634195068de72214a3546ef888e109c94c46eb862a5d1a374c80d100e069ca1146e38ede1b8c42f86310c764afc1fd875c8dc70fdc20092bf0c6a1d7236ec26b11391b6e141932c8da7032c0648c448d9f03f480940dd8036004406e46cb85b60474b3146c5a8121fd235ec83d0ca622ea359c453224d1ac633d8577094215a2355c2af0ee90d4e34583528d3f114c0054037806e525a321c22d301518562138663278218540ef464183de5a9412c46198b2e06042fb4617903e2064040461591021714ada45fd87a607022f8c4a10bb917b634189228b9f1a1449d4041808224d2005c685224e002c0f645cd8cc6504204fc6830cc2218c04f885e813b027404b802c85d71b6c02f826922820baa2e2c0b5009a002a2e1c1ef07ee07822e0c6c1077a0c6436186b70481169e3308685086a077c9e09549224e07b405a800a8b4b10ccab38787257e1ddc040409f8e364afc3a9809e8b472044ad3455f80f64b5a2aec7530e3a02022a9c7bf0b761fd2297d0e520711466a17942307f20fdc98b887d0f3a069a278c84508ae4a52259c58b0cea1772257c681095d12c68aa9408869326bc2ec8348894f0144af0849d0dee173a23ac7550172143a005c00b24a911ce0059810880f002cb0943c580165f021c6c00b2fc10e0600595fe86cf002c1e2436580161f7a1a3c00b2c310bc600587da85a7002c9df416b801605aa15bc00b2eb10a6e00593a68533002cbaf4297801657da14ac00b287d0a0e005960c8503002c9d8427f80164a0a13dc00b2b1d09ae005881a84b3002cad6424d80164fe2121c00b2b51090600595cc844f002cadf420d8016571a0c2c00b0309081e00592c68367002ca8e41a780161fc20cdc00b0ee1064600587e082b7002c964412d80164d6a054c00b2699027e005815a8103002c369402d801600b2039c469305901b696986c10a1d0196343880f10f501869408be703e631f202ec6531efd0166025849680874ecc1c88252806f01044f3403580c2132430b402b8e0a04b2002c0011dd600dc0028f47006a3ddc02184751d92017479986e91eda12ec169893d266a00ac782805926a500ae01b80051e8e00d47bb80431eda11d476480011dd6017479986e909760b4c49e933500da399c2d386410c6e171c258806504b23b8c0158e0a80db0e644be827b1f21017600580051e8e00d47bb804304ba00dc376882b1f221c3423a8ec900023bac42488470c7a19047b685f30ba601cc02e8b29129a1b4c88a87191e0a09840368e67009602a4771836b285901ce7b680351eee1bb40218475000a3d1c01b86370c821324733804b25524d02021c0351eee00147a380370c7a1904021882b00b217cc7b68073099212ec7338f330536012c05440739dc63e442018407099209fc7338f05072e) (ReplayFast.packedGroup 6 0x1a1443e887f8cc21a8243ec87f0a222e94110889d1156221c43e48ab83ee29ca44ec46708d2482491185bf892e125400885be9123119c23694970fa24d1243fc87f112218043078685174a0884350863303ee281c534953902ee226686288938bea204c1af4891974a0884447c1f714b921fe0fb822114cd21f60fb8a7690f307f451f486f8fee176a436c715173521ae22b93c72bbe0852270c46708d20234270485f91b216c2427d2a32fca1aa2424c1c9117521063318431259a20ee2e281de906b0c6491d482da89a19fca19481b8e2a25ec2ee481993de256c293480d8f9221543af95d0900b25ec401c25b0b612006ad98a068ff71a1433186a28fe3176c4bc896c8fc307cc51f47df88d211ac2b985628fb7287458094a714ad1f569c885208fa711b423487ff0bc91e8e28682068f2750c44c7461b8d1251922dcc423269d16d62da861b0b711ce614181f087730c641dc9657049200b2395d1e9209609948e043b186320ec238cc44129951c56235846d1175164624486650286542c29692970b2616440cd80d1013a1ce428047018e8a160428046e98d0a0b4c0f6410f821e191236ec4352fa50546016815102ae033cb8946db8db61b745c0812917ed1b7608f812319191b6e62f8bcf0242363a10fc335043d0e263dc93ae843f4d4410f4017802e0e22366c0170f25146600b85188d8f005c37445c5802e171235fc0170db9027600b809c8abb005c2ae4617802e185a2d2c0170b491a7e00b869e8017005c005409f802e027a353c0170db5170600b85c08c83005c3204615802e1852239c01708e5101e00b84068063005c018438d802e0e321b2c01706c90d1e00b834685e3005c17842d3802e0b4a0b5c01702d50ade00b82b68537005c14d4299802e0a6214bc017052d0a5600b82948507005c141427f802e09fa13dc01704f509ae00b826a84b3005c12c424d802e0932121c0170485090600b8240844f005c113420d802e08320c2c0170309081e00b82068367005c0d941a7802e069a0cdc0170335064600b819082b7005c0ad463f802e26c2040c017010100b600b802c80d301a49ec405780ae1dd2309c5050ead14b6051863f049d12fe0ed81dd07ee11c631881ec844711149374211a30e08448de82612089084613782631ff9083e024800683630f4cb3641a58c2646848b082612021024612f91c080cf47a48d0826322c100e6238967722a609a48c540298d025692012c08b1f55007e2508fde802f00a4186830f060e024422486cd0d8e005c00f820f004a1c6407795e30f46449c31e92990846109c06d803915822a5c5568b6915ae29ac3cb8217018e41ba01cc1f914e2292452286f314e900a604886c7003e00a403380390e2a1a9c1018579034a1c640d883050602114c5418aa32a6658ac58292c315f21afc107800722de12842c08af283632c6c36686c7003e009455b87a301de43ca0d2c7190361021e3269457292d00e6014803900ce2c3420a81a5060a56845b48887010d06960148039155a2c34033801f004a2b04b66822316d100e60148b0d00ce0c2c1808ac10e2a1a9c21892cb034a2d345b488870d4e2a5c58682110a5a2bb401c8239250e46841e984be810f2c3421f87150d4e1c042968453010e2bb4a99845f24ba2d6235fc701042e2b22033c02901222c4c1018b62805302440148066842b1a1437c95e2805300a40489505042a295435f8017041e598c5d286a515fe4d0457985830f6a1cac57c970908f20324845908d098e421a380c42d02821c04a70469d8d0a1a720d8c1b11636221458947bf8656014c2e547bba8ea53e443d438981da03ac01682d32b550e161c4838508150bb608382ed135d1c2ebf2974c835306a40f646fb8df61c2a3d7c6b709311ea6405832107211e9632a81290b651e4e33387e528461de43b7885d105e0fe439b88e901011e3e39f971c8f17195c282862e800720cc00188388eef10d4bf14775869a23023b9c01500220622389c889110a2fc2381c7ed2d8e1b2a374d0ad079220443cc879d05e220ca28cc6e90fca146230cc4412c39028e33280a2896717fc25944f18d1613c207ec4c901f903de26780f6810f1c4c043428f808e0a3a2d3c6890c3114ce38185a688df197423743af877a0eba112c1b704490a06200828088eb14cc23a47718002392a3b6c44124f90ca620e832886df110c1b7476bad4a582a14ad40d0529090622682408ed3577cb41438d885a0e321eec4212e3d0c9e1ee83268eaf19ecb194755883e57123a9c4452ce91d36222926a8e971a2cbdc434180020d02204c3c92e710a0620482808e7b1f94b17473388965452398d6232a250b6eb31832b05b513d6421974a8123024429e8091086a19bc01284f48e130e6c18a9764812302443848715af26080ca954487a96610a433784872bdd1c4e3898ac907422b1a384c9250051024642180908ddf3fd4131902682fb0f240be46d18f660b5a2a1c7ad0d4908560fb8214870f12848fc423f84c6393a10ac21503fa281210aca7108b21afc00b852d149e150c368823f1116221c5358a75070e1a0c37c83d32b4a2924530849d2e12085438488390f921bbc521830b2d9e2912377c211002e007c12e83a10472029c83a918f0b0a145c8c94215842a083c413874706ae10ac188423f94e214b452785430da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139e34e8b6a894f056c3574195884a0654a938b64835b19f422187ff02be1f4c1cf8315290506562128197084a065406c8aaf0cd24ac497480d102b606b44bf9267084e1094187830728a62a645618aef01d20efe1508718835b19f4212846d08d217742ed815d02be1fdc9718aef00f20f0c1c94195884a19a4233846b1682195c0ca857303fa2c3c95880c10a42255479086c8832b10945a086570cfa19a4233846d08d211ac2b981fd161e4ac4060852112aa25e436485dd1e923cdc0ca84e70b0d068621384490c810636212846d08d2200c41f867d0bf629b40c681ad16ca194c2538b41077e18c40d081fd161e11240f6815d0bba206c4bf88ab12a6227459744a78cda0efe21281ad16ca194c33e85d108ce11b423481a103fa2c3c97481170b6225b44bc86c90bba22ac0ae92e30abe3cda0d6c4350cde166c95195e110c2129a0cbc1fd161d063621285fb14da200c2cd85d108ce11a40d6880523ea405c03a818d0ca2194c5a08b65086a237c9af912d03fa057c0cb8b0f15de0efc8e448df886a53fc464899b10fb0b4cac4480588ce3c820d6c803100a19440d648058cfa0686233846d08d206540d088050bb906b604685fb084a2d045978581084a022c54c846703fa04040d68b0f07aa471a2fdc80308ce21f4790880310fa166c2e8846911c23cdc2fd88df1cb12386401887d08d222ac46fc64908ce11b423481950342201425948ab9e6e139e2738e5890fb19240c6c67d107e119c236818c8bf701d4bf585fa831b1b2440d896d03190ec61de83b09093112423892e89007109434e87e183fe2daa351c3092f2906360c685b08d3b038c3c6959b0fee11b4234846b0cf6176c4bf88a3265215aa1b9c23906e51096351842489c3119c236846b11cd1096212869d0fc22d84a768a68884b1a7427088df0b361f845d286a316562d84341946f08962d7c40188ab0d4253eca36865f15aa109459f89f31555200e351869d0fc22d8443e88df0caa119c2368803109121f627088df0fc204840948a2f29f62b52424c6a30fc2138434e8b610a521e34299896308d211ac99485648d471a742708ba50d46245459c46a391be180429984e111be11a423595b50e96220234ec4e111be1a8c34e81c90caa2124300887d11d1212633e883f0e2a25ec27088df174a22040ae88e90fa6180c572945514451a76a6384e10e222414424869d0d4619f4270894112aa25e430a84e111be2e94236846914ba180447049418a661384233846b0a3e14843b380c127a60c34523490589c2185453948e18bba21f60ae88808d3b237c32884e10d3a212630a8a628d3b191c34e46a38fc21a8c534861509c11a8e41f853309c2237c3f0846908d6072432a867f0e2a258c2b08797060e2afa299c56d0d49138646f87e110fa2e94236846908d62bd4583860109c228742998b1d107e19f4342945515c21ffc2ed897b11c215b43fd86a314ae191c42448e190fa14cc58e87e1160e138450e945515c2237c5d28af50c0211b4234867d0ffe176c45089fb2ee625fc451846b0ac61e5c07286b3157114ce43e8533162a4c342b688df0fc22c1c5d28af50c0211a423593c7265a1d2e0ae80e52a6d14ce43e88df0fc22c1c5d28af50c0211a4299874b1e6d14ce46f8653107a21f43f08b07174a2bd430093c702ba2412270c87d0fc22c1c2998a570392237c32a812108ce2e9457a860108da16c44b6846b09c22c5441e867b1259138643e87e1160e14cc52b81c911be19540908467174a2bd4300846d0b6225b43648b1d12e6254c986856d09c11b26236846b107e19f4496453391be1f8443e8b07174a2bd4300853312fe254c47084e08a671f8443e8b070a662c7433e88df174a2bd4300846d08d217740ae815f0d0a1b22299c94111be1f8443e8b07174a2bd4300846708da11a422b93c70a66057458a86530b6225b44bc867b0bb9250633188df10fa045c09195c11595237e4a0887d11be2c743978b00928360044a0494388da11a4235867b0ac254d42ed486d88da11a4436494191be2d5c48ac5430a51241633d881a91bf237c43e89050442295a482c8df0d0a1854a048a6691bf1a1441f87e10d4a5024ad8856d1692197c33e88df16791b263648ae091d320fc33e881a91cf1944290819f0b61238643e8ba50aee2bd246fc65908ce11b423588dd839203243ea45e786d6179a46ccb3d275a28a2463c46708d6195ca4094a88fc31a0410d80290d0221f45d2846708da11ac46387e1107e236452b8af515f607242bd80c90a42255433f892c91b31f843408029118e23640e481f311ba032441f846708da11ac33f892f0d4a256c2b6852091bb56cc51448d98052298c340887f14e60c341838a472bb2292a3f0c87d11b21cccad987e091b3295c58e81f307662872463c6470d411f863f08a76903711b4234881a8e974cb4915874a918754d42b548bf840e00b424985c6916f1f64113487da98e21f4ad8866303ee298a447d23325ae1adc008849890fb223c25b887c915f126423748ab9156183c3048b48915728b43008a2e911f22ac43e8ba52b3608840719451115e223c23481f70af6299c30087ad242122be0fb8a6891571cbc43e489d8af61382449d53902ee4e742c7889290fb1a14a04887c905b20fc236846b10591a7e21892cd019e077c06a869e90fb) (q (ReplayFast.packedGroup 6 0x1a761018b1c876b4eb451f84250fc102be5ab83b50fa22b7434e80af16391a76a0688788b2f165c0c0813b25b90ed65ab842516d61934233846d0b5e25c44f683b5163a109cad988c91336101a2eec5dd29561a743bf8b468d3b177434e87d38a7a2cfa34ec435285e547ca55869d296254fa34ec7d90de2119c23480650aba47d22eec511084a119c236846b2956549ca8f81b30ebe200c3e485dd0b5e25cc4ad851f0ae22d6c2718b6a8bbb2d245ab84e38f3a0192270c307149512ce2708a57031a29a42128a6d03fe20021f6c797289a259c2b542ef88d211ac0f1c6770ac5063623481e309c6295c34e818d14ee4f1c0ae85dd0d16248c98a8f44831b1a740f184e314ae06341f6842514da11a441f84b30fa629443fb83d702ea54ec1c9893f05de292c79b882c8d3b078c2718a57084a29b40c6869d14ee2214ac88a728d3b10940f18a6d0d322244acd45dd83c60fb42128a6d0cea3dac40d44e78fee566a271c1e309c310941018a6c87db078c2128a6d06d31924533864b14c61934c078a7283c70634271836907da078ca53880283c710945a0846d08d2078c4b089790cf61f7c2ee80e501d205749788ac283c719bc233846b12aa25b427081e3004e149a270c42508ce11b408b81430b622d3a1f6c18d09c60da41f694ff0cea0da4233846d08d2045c0a18803167a16c44b689790bba05741018afb270e1b7497143ed831a138c1b4818b0afa53fc08b92a30182138410195910fb50da634e836907da139c33a88e908ce11ac1018afb0afa238434d89a5133e2a944ab843129ee1482470c88512822c74448c7f701c61e344a144e787da0da434e88e9107a1094233846d08d62d0458784e7155e1d9c065852712be256c0ec875507e219ec49744e7886210940ef863109ce109444384b324f22bba402c46708d62064bad41e3884a030406581e308622aba259c67d08da11a43ff96e328390fb61b4869d11d21094233846b14fe03041f68b4109661d2e2b98520896710949d68b4f08ce11b44ac89710b5e1f243e896d115b10fb61b48a7f275a1a7447483ed0af212ca2fdc3d70a8d12ce974863108d211ac42484490e9607ba1f6c6750182119c236846908d62cf42be852112aa25e42ee815d10910da634e88e908ce11ac08b81430282201448280c111c219d41b48b3d0afa14844ab899f0d361a8c2fd436991c219d421388e9107a119c23684690b620fa44b6825b07c20fb44bc899f2f4e12cc1b488910d3615f4568436988ce23a423685b112ee229c34c938309c22b9c568836929e923862128b4f168215cc27048058282050c21288e1169e2b64587880510bd23860a1814111c2045c4748945128f080c58049458cea119c23684690b6225b412d8979133e5e9c3fb89410afa1a6a4a0c88b110a566c58e48e1884a2d0457d8b3d11c22b42482d2b10c6211240f681b730051a76212846708da11a45a28b650afa19d43258905022e050c5aa85b109c225b406080cb12f22acc2ee843102ba080c0f0869d162924162128b65120a29fc4734905884a2d9432586750afa119c236846908d60304290895512f217740ae820310922c52474c4250c9a195c5a04803884a200c5a7865116812386445885e91bf119c23587670a4e256c4f794a90032222c58e48ab82d62122401c6490c962cf2271c18d0a7a138c3c9c14324b25d8c45544e3900619b427180d92ec62aa41018b0125d24ac409a80d102d64f1c4368b570bf651ac55e44e3900619d4470864d0cea19b4233846d08d211aca0697630406138c46f8aca89c719d442f87930fa21a647b0846708d223a47a48f3709c63c82474c46724ee3c82470cb5511c2239e1018b1491c35d8c324866d08ce11b4234846b11bf4ba4958811701a216c40b5857912da4b8c4b080e50ac5200e2128b65084a200ca06976315b2217c5a7814324b222aea8983f901a258d40b5802d07ee2276b2281e890db114c14181e890bf194c4484803884a200c33e84e6900710943368803161e201644384e68f2720f4233846d08d6194c3e8879290071094233846d08d2109c9d692852706077c5a78ad915de045c20d87d1062a16d44b6897712f2229c2ee85db06d20cea1f4c46708da11ac324885e8703034413ec16b278d0636212818d1466281c13e86490c9a28b4a938a3884fb109451986750ba211b423488050fee5e9c13e8a3f10da28e41c0888b0d4628721c0c46b08da25ec41e88bb08ae1a2c1f683e107d2260c49089e9278e5a941c08a2d0342200a1c0c8530f9205743fb8891142e204450c95df0ee60dc41cc838090db10d42128a3308d211b440287f72f4e25ec12d84672a3e1f242d7942f145909f62128a3308d211b440287f72f4e22844fd883f0fa609f44428a1d1472547c4149802900b1094519867508ce11b4234846b100a5e9c4bd88a113f621b451f883f0fa609f445d8885143a3cb451c94b3295e54fa436c425146611a423688052f4e25ec33a846b2cb228e441e8f65117520164028a3f278e057422b8425146619d4236846908d617744bf88a30d16575c0f7878d01ca15aa402c7ff14325324401ca1d084a080c51947d38cea11b423497a710da22841f495028aa3154434d469d889211c22a8c5510a4117ee5aa888516ad06360ff818c832b1a2c0d0418d831a10945368b4f032a) (ReplayFast.packedGroup 6 0x6561da94fe831b02bc0c68197032a080416b860d0c0e2d5c3998b4885af28fc516873304fb17fc5174201832a080451f8a2d0bfe12dc51742018c1a1f4a0cac84b0402574c0ca9795147d06563088607032a09f2100c84b05ae1844303820115ea02e458342d78406287213ecb3901722d820cbc203015e06340cb851f275a544c34e8afb2ec60e020cbc6950d2e1a3c326883d08ce11b42358511032e12cc3af87e10fbe09f449689550a420304a8994e10eb6170c40285ff292e2b5455095150862593a13ec7df0d1e1a5c34a87e10c9a12cc3af81970a2220b443c885f0d2e0b5c02880cf04f921e65548ab50bfe0ecc555482da5964eb41018aa48fbf1a3c34b86950c9a20f4233846d08d620b4060852112aa1f7c496485f96ae17fca4b8b610fb62b72416c68f0d2e1a543f0864d032e544ca7085c3100a17fca4b83b315a92016a898aa9061a251a3f0c64d09661d7c0cb8511107a119c236846b13ce27bc496895b0a420304a8994e10b860b5c79847df88ce3cc216bd5130eb60b5a2e1cb5715ba1f7c55a42d7a9c2170c16b47df886252f42a845c38bfe115ca998ad504f61f4437b8f8c85af544c554843105ae4f1c0ed82a9027e05aa2c8c76710091546233846d0fa2525c9a185b68a3f147c1d9851f168e2c745ab866d2ec64acc30592e901a22ce409a809d07ae5424016451f87d2155c5b085ff16ad0636057818d0a3e15442c885ff0c0e221434a85c304062c0457d92cb032e2a922e1d3ad11b2065c1868aa88b23181c4428a290d2a065c5068203061a28722a9c5810b21154628f85ff0c0e080c2a892b325362c040a18a1c8aa3147c30386050bfe080c34a80d90cda2214326846708d211ac06b80d10aa228b450e8a23141a109c97481a10912107c9b4815b0c72607c37287c91422214c43689e700fe3c6c364455181a2035c336816b0aa22c941f492e907ae04d404e81c48aa34eb492c814315ea0fdcb4e824e8a3f221428f8b3f0aa207fc1018a2f160e4eb4a068b49292e2b522a8c64d08ce11b44f689710aa2035c06881ff040628bc58393ad281a22ac5a48ad5022e1f442db4551a56621e228fc8850d2a065c555830d10f112ce233846d08d6147c4ad89ef07c621521f4cb070bfe2c020c6c18d07d212ae92c83f72a650fa60c688850cf20fa4ad981772a6654e41fb843908a61f6c259807b01de02d40f0863309564312259c8850cf217e4255c7f710e227e44f4949704062b2a201c0b5037e5914022802c87d30634ad98946831b07fc0c640b98d12574c2c78669076a498c0ef85c703ba1fa41fb83fd091e154c0f680b903090ed6344858f027a053414b954b030a00b4255861a852f1a242c7866903d607bc2e1818508064d2a111c2a10445065e3b388c6831b02bc34482030d2a2874224816703da03940c68a290cda4acc2e292e8831b1f7c4f38019061a2832057c18d096602bc0cb83e9076a07fc2a8864d110a19e43448203143a11240b381a12d4a0394516885f142e0a5c514857d0d3626743efc96105dd154644286792b6654cc1fb925904061934233846b1602217c56594e1281a03043ef855115f51f7e2be8afa8fa7080458043b5910a21943e98b3f0fbe2b5442f8b49076a19349d692cb105a544a3efc679110a1f4c59f95d316921934233846b10f215c434d899f12ae096c29087df0fc121e61018b06905b030446f8aaa8fa70ed4a068ad510be1e4c5a443e9831a20b443c8a2f16be065c05784b30fa6144433c883f08ce549cb378b492a7e2b540918f2107d121e625988790bba20b40cb81ff147121e6416819710f22c541008a3890f320b40578197096621e4482853d111219e441f846708da11ac49f892f0c961a6c4ce899f125a255c28f875f0eee4c04790493f8ae224be1008a28920b20b450e81ff032d21e6a7f84b2905b20b4259818d120a21e4259882d015e065c33c883f08ce045c0a1813f125e2c5458084352a3e0fa429e936b1e4124be259818d105a56cc482cb5f160e19bc21a94ff25465404a789383270e0c3c08b80c115aa1d7c5748aab294a2a4a470c25b133e22462bc869a90f353fcad98b14905b080c0cbc0af096606342128b5b032e28cc416953910f22d9495180b509e521e62128b0f2a66114c56183f724b22d3caa18aef110e4a1c3ed8ad8905b1094259818d16b610940cb881bab6628ca0cbc42508ce11ac0cb8b6503fa2c3c213881b155e1a240b38449034207b45a78653105a077c53f866d01822d043b3852712b225c43f0812306122b62416c653084a119c23581170b8a1f8495989731682256c3b380cb0a4d206e21281fd061a2c3a0cbc4250bba065a400c1b310265aba3f0c46708da194c2d847df818252fa2eec68902ce112495194ff06b317140f640af8966063421280af06b217745ad8733161d177625b8b070aae0ed60ff8a2e86b3109410181fd16b60ecc51940af831a12cc2ee8b71015e2d1c2128b6b0afa1934233846d08d61f7c060852112b225c41018b1d084e0ed45ab85b10b5e045c3e487d115ba0f341ac83ff08c91f7e2128b6b0fbe045c53f869c8fbf10945b5857d0c9a119c236846b0fbe147c4ac895b12e227bc2d88b57076a2c74445975a8fbf10945b58767156a0c3434e47db82ee05042fe40af831a2d8425985dd16e202bc2128b6b076a))) (q (ReplayFast.packedGroup 6 0x5bea2e2d5a109c116461018df88a4f1e34071436f8a4e30441b786a30b21165618a946286df149c71b83070a4e38d46bb859518220c341b745c3a7be259ca26436f907a34f420f8d3d0542109c2228309061e367cbcd980328a633d41cc8dcf0116085c18a823904e623ac494836f1dd11656608859183e632a212cc0ed04b1149e183852703fe1a8c0fc8b868aa30c345d845278a4e07fc5e28c15110a0c34a358bb08a4f07fc609451f901a214a270c885111637ea259c1f9195511c618c83e684ab468412a916088db53a4129807d25c511ae10b839d22c1088e3cb822288d3198c9e081df009a113c37480b5224d119eb5194e1016a05aa212d3fb2a59101ea7f81352546552443680d102d50fb611693e90f7d0fa609e824e87c3150c07142df922e23fc21d823905bd0c863908320876b165404043698dee12520a7c737034d02be05781f9029d0d663bc981686434b0c98a807b22f50bbe40894cf0c72089485d90ad0f3a1e640d3972701010896190956483ab5ab4ac987e707a606b60d388131065066640988090101065e15682d2829f10940a78b0f03ee02ba0a8c75f2845053e212814f169e02bc0a8865b295e2d920a8c425032e2dac41f80af039211b42358199125a24ac46589ff035a28cc0ea8b5b061a2abc20e80c703a2045c0218aef2ee61e5c0a8404388920f04a9d8175270606f41fc8307061e01bc021959483ab109440d81ad83e602ba0ccc425032e19fc5b5414f884a02bc0a781f31465053e0578655084a065c5b581c906122b64ad9959116b62d9436487d112da053a0cbc425096e2d6c9e3815d0d16115c0f780e50cf611b4234846b2b36038c3fb878d118617920c6c7990dc5053e057846708da04a42db40af884a06340a78b4f14da065c9518b65015e4a6c0ed8b4108622abc0658198815f10940c681d5161e29b40cb92a316ca053c5a780af022e08941fb840108ae07845b586310c6a06b44438ad9028204ec0a58a33076a180c0f28b5b017e0612112c117084a06340ea8b0f029e2d3c536819725462d9432982250aa22b640a08368844b10940c681d5161e29b40cb92a316ca053c5a780af110e0bbc5b58b5b0d164f1cb3f959b0c0209ecb52958925f64c54597873f2d8e1bdc27e41d5831a10945368197029e2d3c0578467089229fc958863103da042c0ea8a330c062d6caa18aef0612600c56c9303044a0f541868307153205945578ac30472085c8a241d5884a0634536819f889252ea0cbc425031a053c5a78a6d015e065c0cf8b0f0892074c5ad8603297628ca0e9c4490d120d640b3419f884a06341b48425031a29b40cb81d5022e053c5a7846708da4a1456c81d324f22bbc0cf8b650ca61f442db94870e11067e0cb81170182053c0cf43b587d207aa0e9c425031a29b40cb81d5250a2b6408b80c1029e2d3c3458b6b035a2d940cfc425031a2d3c536846708da11aca8f94ab0f921d7c3bf8b411006149c0cf85b6835b194c4438550832f10940c6814f169e29b4a7f8b650ca6065c5a0866d01ae034497481df2b822c3c1fc83f715b206b42a88123146605acb4f81ae832f06342128a6d29fe2d94060814f169e065c319863103322abc06a80cf03a62c3c0fe8a3302d611c40f583ff022a100a0e9c425031a29b406780d5015e101c4558b5b0c0628ca0ccc653084a119c23587670a4e257c4ad81d913de52a4a5687d115b20c245879521110e06620cbc18d084a29b4a7f8b650ca6119c23581df2b8210c456c8aaf0fa21d9c40c94ac829f10940c68a6d0cd2053c9748b0f032e2d940fe81dd03be28cc06083f907ee10c4b1a81ad155e06bc5a088e90b2106bebb180d1070205ac44e41ad884a221c5b595a12dd506665b595a11585053e0c6842514da02bc234814314660ed40cc814f265a2daa0ccc1d30b8a096403d806f033206bc7e94151860e2b0a0a7c425031a29b41da81d3029e2b640a18a33029a04f40cb8b65052e2d6c0d68aef07c20fa4a97838102a22d04b158aae87d319fc212846908d6039414183ed15850a5e0e9814d052e171412c807b0c350f86212888728a62c3a1dac425031a29b433483b525622c3a0f8c689030a07c21dac425031a29b40a1836983fa28ca177c425110e12dc5b54197884a0634a938a6c831b06341b480af0d2e065a13ec7ed1041065e0c681970406295a0cbc18d04fa29dc41f80af0cee065c17789e90e2a0f84ad9844914d2181452e95b93026589453942ef831a27e4a2684e084fb06341018a57015e1a5499680e505de54d433b8197031a11b423495b30d164f1c534815d0bca1fdc4914201850607ba0cbc18d03fe281a0c6c0af031a065c10085c3076a07fc13e8a2d0c16288c2ee84b31112147a13ec3e90c1a09f21f4ca2d0c0e2d221dac0af031a065c2e183b5040656441f443b5815e06340cb85c329fe04d4aa492a32a7202d4016807b0769170e5aa860d0bfe28e45af95b311cd147e23384690a7a06cca9f84a923f112ce580860d143908060cb818d015e08042598b570c1617fc59c8b61076a12a40d944b3815e06340cb965904010ed6a55846708d24a8caf0869723f10e0606880d7005908065b88b550bfe080216bd3c7265a05cca8997630d4e4df2100c4b716bd065e0c680af2a4e065c5af860714724eb4473419781722cd430884ab1471) (q (ReplayFast.packedGroup 6 0xc542e18d4c8e471c8c2e18d608e4715f433c883f0b86356c28287d1010e525c7c6947b13ce16762ce892c8e0336142e18d468c871714a9c81770d120f64b3281c52efa04d4050802d016a496c31985f527fa17da10cc43104310bfe346864308a654cc17f931e8c870c2caa18689061a4d8cbdd83b32a6605dca9c83f701ca080c0fc8c8918da312c11c86430d8a321c44284548d8b144c27c882929dd190e0e0977d0c1a1d14b6388371dce0adc518460d838a0704023963a88ab1e5cbc0944c84d709ac22a44b3803a00440ab420b849a1e7410541f581be002cac8800b0cde037c95881f501a2121a0fac4b30016210c33780df08924ac421486dd2bde5f9497180b70ed216e40fa40df81be1c4400543e182321ad206fc00b0c1a37dc1f082a70a7a002ca8094ff026a10d4aa492a31086190c6bb845303520a6436280de8c87388cb2c8e370cde5d5427c8d3c8c1b002c306820303f2320c21a94b1001610d4b2c8dfb29fe04d4a8092a30cde210c6f386431aba06a422982992bde1b1605b868f88161f04a8f4643aeaa13e468f461b8f0e09322c8d617014614b4bfc87a289c3549c42744b3a70e002a233c0d500590fa62c983e882271f0c089859887c3183430d8c1086cf1c8c41242a7840607dc65441a988a60a9c21885c5002e21b4141816b2d6207ba00bc16d026a06a2005c46707c2002c00b83671a7e18542249455298e600465594eb1ba21f7c7168da128160c544658803083a072415084b3088224a441f8e3887c3005c6fc801707c2119a259c0c7265253ec6d085ed0fee14a43c6888128aa057430f8dd088cf005c16bce350966138416b4367861a0d9c00b8df907c307dc1108caa86cf0c3416bc0170b2238d20d7c2392d15005e00b800b035e1a941eb87ad0f6a14a441c88370f7a1a14a2a8309104a1adc36241af8016005c0d786f905ae531c1b38887044207dc656436783ee088464c962b060230fa16bd4c71bce195c342845303de03942828573044260043528c831bde161421080c91bba11e4290895f11722354081940b03a2020c6c381172f8506be16b81f705ae005c0d7822118a632b444386852b4a170c64c42d7802e35740d78dfb0442320c32d8685174a5024ad286a51bba37bc6f3856d08f203249ef8505101a258a13fc4790a4106be1f08017802e1164183868e828f051c0e0401788ce06bc16b800b2b4238dc443843f03ee32a400b8d3d2c56388ca0697631b3e09fc1668e2b24b2544c1fc80d12c6a211a13fd40d1b3e0e6c1d38dcf06ce33d200bc5c504fe4b2c6cf8e2b059a0e6c1d38dcf19ea005ca9d4467840606ba1b7c86d0c7204d496a41af85ae06bc00542d78c8635dc1b7800b03ee32a423388871c6e09ecb3f82d7108a115c34593c7265a588caf186bb1c4605b4a7080bb0646576420584311a79119e0fb8ca91aee119c71b870128d634f2380c0d90b86388a233c1f7195235dc2338d3d11f20b5c71144678d1649e46e7932d278e4b2c2338e2b250e367a321c20306dd1716218979685db0bb4a0d41af9bee07e464185790b8a0c0468f962b1bce5d8ca068d870b8a19dc22981af1bde021c3058ddd0b020c146c386431a3d06be92c81432a260fe4b1a81ae8c87190c66a468f907a002c1b7868f1aee138465481c908420c3469e80c70e0238dc2228d77054211241eb83092d6a367c18783f919ea0f9c10b8dcf05720c549db47018892587c34593c7265a373c0ae80e5264253acacd878d1b3e1fdc30f468f801607e4270830d187e07e422483d706121194632830f07f230a41f382171032210412a88850d3232b434580e30f761eb48c944e1833e002a1b7c00b1bee35740fc8c8306de347caec8de705ae138434742d78cda211413d83530d164cb435d8023017a0b5cb48436f9bee07e4641800b0e0210c41b747019aba0c2c66a80d91bce15f42e18dfb08ae038c09896850f5a36bc11c91b28dd31ba4380485f8cda4accbb192e901a204d4423c16b10d9210663a8c65073a30a2416c62d05d1206e13896fe9033314c63a82391851201e31895ec8fbf1f7c06580c9187d1f7e69780c719310dbe270959b2cfe211422b868b265a4f1caf1880702da119c05d978880170dbc0058c1303fa1f7c6fc480d92ae1482402d389293d200e1838d788fbf07cc30a8caa8fa702b47f2400b86de1f4c2a8800b298e300a005c00b110e30542d1886a801707dc5c386632c562ec496684310d3e033c06a81df178a002c22b87de8fc31d1c41847df8b8630523e9c1fd0aa11efe42393068d3f198c34f42ed93821efa057c0af05d9046605781188f7f02bc4c84701815e264a35ac0af0d691ba6057889a8b9f02bc44a45518aa2173c1838bec8aa3173c5f6836f298e2f1460195d90aa1173e2e786e903e61c041b747158ca61f44ba74701a98e32641868c3f2bb20c1c62946e98b9e07cc64146e385421d52364c4f70e42262a34ec8c5115a45922e7c36f0cc61a1430a869d08a6173c35981ed01d621041c68d1f1b0e1fec2b685832812379c6f780cb0a0a1f449f0469d86de185434286631aba1fec2b685850b0637746f385050cae576468f843124b611a4060886b1bf64f7c4b189572812148423c8dee8d1f51ac6fd461189121c021b7c61118220dbc30dc1fd1bed18461b7860d83fe080c5f646078506) (ReplayFast.packedGroup 6 0x8343f047878fa25d5a135c18d04d61de495f461b831a13e428986310f0e186c3ec887b0f3a02022d5c68b08ae586c99641cbab4216aa006c68b08ae5a949e3932d108a10a400694e305f2072a4a9c2ad12a5065e0cb88bc93630fac19b43b18fce0ec24d7c7ff292926b62149452935715c411a49a38ffe08ca4a0d41d289a3122366d4230d9a1c2e3bc876f041906b63ec882e815f02bc4b781ff04062fa2057c0af035a545c0ff896f0e161c4c4a08bf29327264c692888b1a89264e44488851a45263e1018ba8815f1a240d682ff03fe080c22981ef131e02bc36e8307132358ac5f8498f860e2ea2057c68d060e4c7a035c06b015d263640f888b196525be18381ac92a711349a74923819630d247ec9331225207e64388851911200e10b916e835b23f439981ac8323112c34381ed02ce2114214932110c60be440f840b03220442212c76708491bce2208802835b06b449186f303fe2f02491c1ad03fe3022379c1ad11fa0bfc0ff8bad03f22e0c2ee86f3180d200e11c97a08f8b50e4a9641ad91fa06b440185dd0f89200e0d682ff03fe2f24461962b17451f160ff8922835b23f44018429035a514c17f84e101c20c3c22481670f8a5db40ff890512a61a5c34c898916ea4a3c4b7980a931307e45bd496f8f6a452a401c8fd05fe07fc4b78803130b2074442895892df07fc47e82ff100625ba4bec60b010d25be40e88f9120925660fc8b8c92a707e45ba80cb0eda2df2482c1f916ed20760fc8b8a874b256ca9641ad8fce5ab4ac983cd03590dce1d2837290175efca5797c89007109c224868903425b0cb73937b061207b49c081da8e3f1c7cb10478b87fe5b523b6c23920f50b5604182d4817f04b405f42df87420b7a1bfc83d0f15085622b821482cb0dfc0b246c18ae224121a8c3511005082e360820a8e4b10ac40e4219879e08622dcc3d924ad15464258550888f111c2dc46d58c061b52354c4430d51089640582248b8311342e0451b88ae1db2119c5ff046509e628d82788d53057c39244b18cba12c230bd5270d5106460c6842f129e0644319885b0ef2069c30b87c692a315c42ba8dd891fb15e447e494f885e064442e494d8ae231fa4a5cde3110a37824a4cdf5110a37ca23ecdb5110a36ca23dc47d08f61ba24a3c313072125166d994a91a1d250e6b088851ac51586222879710ea15843fb949091fb080c47e49419112222c25b8c1a927f104499c48fd8e1612dc0ff88fc925f0a84b6c48fd97d22ef45f88bf30a0a2214372470ba6c64a8c21a866f2dda50bc17f870a91cf54b44af81d92a2108d613b944c82d3349447c8dec80a708d4029804f02d10bae26b82ea8f8b53a43e2437f86ee23f41bf85f885e30bc4418449d809612723e2c1872d66239a321c7c50c85248e0fc8b78920b19dca2f4331866243f2474c6312771239e0c3967903e117de02580470b8d17ce2f985f68123024441c480d838e4c0427e409189ee13fc02597fa80cf019c048826704da454a395c72b101a404413491a084bf001c473826d04be46c2473d1db04c6464a46fc0e90e990246048918a8be74bfc2f948d98c6218ec2a748c781ba5a623dec64d0c96301a16ac2d52fdd06763de819c91872f2c4428bc891832e844428b9e817f00b423380be89cb0aa427248aba5425d3a44ecdeb110a37b244dcd8d110a362a44cc4f7009613fa3f5c7eb0e7e20e244ad6e7030d21e633b85050ae2158a386c30118950d26386834890d7163caa6484f8c9e1924640453f8bee17cc0bd853e83335dc4409819882fb05f43a38408908f05dc3448898815702ac2fc45c9840e1722420c759017a143a3adc29d0eb613f22d2c66f1026169241ac3230d864fb2411c3bd10691ab631986ac903b1014ae4481b904620749ab48198a1a056a406c81b0e5520260748d6290070004b474555aa5203dc2aa91f28fbf10fc22297fc8e73114c39c42f18d6e1fd20ccc58f05e20664248981e82af12cc7f081568f87004c0ab816882e305ec0b84467819e119a3ddc17b0bea01d40df47a39bd63794a4b8d8488031004b52812c83031a2422981ef03da0604141472381de07aa380c2392e1905c60b8802c8de305c409a81c08c8704b4205460d8cee15c404342ff86020c3417f459d8b86301a14bc4310cd2496c14b81de89cb033c05f863524b511861cf846085ff139417f820303fe167430684b717e518360ff93870e25167627281ff04062ef417f80d917d212dc2e18bf289d7170c5f444e585fe1b143fb95392a86190ca7487db09560ecc34682030b3a1a6434b84e51052547c3a184eb1c02358c6da8df51b1a08e43e891b889d722146b081af1b65139632185c52a7205dc1d986892cca0714bbe860d026a00b405a92a324b61d0c31985f509ca13ac91791d904ce46ba2cec6c51012171432187db2a7205dc25584310d121674b3281c52efa04d401680b52546496c31985f509ca20e446087f50de228c2362c5c52a7205dc2fc85a7218a01ec319802d016a496a2cec1770d121b141cc95392a86190ca7487db09560ecc06c97a90e0238046b18ded1b6a37d466d8d8d107a0c543e89497047219dc282947b13ce46ec781859c8e0303643ed870109565ea41cc95392a86190c07281770f461c8c41485f9218a01ec319937d24b51e8e6d58d5919a608e422a47238e46)))) (q (q (ReplayFast.packedGroup 6 0x74c0f049cf9112222c6bf49cb88225b22154c2a922f127260229136938f5b9c9bd49c586165eea4e1d3c702da4cb41d9868b108a19b43c98353017a19142cc89bf8d7609ea215c53d0dba54e21f2cc45283a30d2115c42b07a6113c18c83e504560aac10649bb9112222c6d340d582825384ae080d5019e18c40b581eb2e2a06f24dac3d9062126ce9bc81c6926f2f8460c87ff18210be6422845701c6566c99682f9278d22fe18a84412ea64f3a15ac315082e24dc15a890d2e85150633288be856b20f449a8937125227a415a42bb8a820aea34fd05f0d3d0b8613490c682df05bcb994275847a0b8437f8274935f23747f5918904d245424b9c1d72c8104561fc8114929f5bdc6a042f985f24dd248ac7a701c5237646e826304de3ffa46ed1bf04c24122132c8dd04ca099c1388ffc84cb46f4132904491bb479c8078269233122c681997b3098e408a43fc055093121eeafa97fa90a31f5c9ff97728ff721446ef47d78cfa25ca3d2c34729fd0f9e1e483e6849b516c4cc418d8cd61dfc2f787d929620fdc3c2818d049a5aec040479da94a335a31fd48b0a9618fc431470b8cfa1aa43ff815f10f51c16664831519a11bce6be8dd5047233ea35fc56d0acd091e12380808d3f249ca68854e8927152c2a684930a1a00b2029c4350cde52d40294613908e54e22e9d40f02525c5a2d8c9332df116863cb86f324d25dca1fac315107e22c41fa88671236518a2b5c21719a1009e38482a11222075c01382be8a2f141441f8659039204a42c589b91176232c4b689f912c6502c43a85670ad6145c2e985b08a53113c1f344a58792508c385972888d320fc2c594332ee5111e21f927086f705dc0e242df85be0e8438242158bf21ab42ae92be826f04dc0a2802c82670dec6d240cd9a4203346424093935e04cc0498615061a530c070821517062eb460080c7122a302418486a517a205543d6812920c61e5c1838bc0842b18541868093298656d410a9461088e2e9418486a50f5a0c1c23486e701c25b9c3ce8497094a2f0c5d189f317711296baa8797175e11e48484447976a0c1c3eb4215861a2454a308bb7183657641838bca812760040498c031802162c30a8b83061a1c445d68c07018e2e941848bf517a218043e8940b28e21e92049c4590126212c2a886152b6a0c340728215175e57544aa8961174a0c243098468842b0c34440815d2b6a03944258ba5061211a42bd86012c7d024e30a8215107e1c44005867d061a0c2404942158e22306c5c588450a52112c34195a1061a085406488810f5a588c2d585732bbe3a0c22384a50125158633d918c88d32eac5fe8b8117ee27cc5e7409398262ed45c58c0d01262f5a099c9af08d22fa40e58bf302661a042d08ba5281250445f3822117d618cc2bd8b7f0192141433f827f12aa27d44b085610d7d1686099868103962fcc41f8be91752032c2e68b7f0392196420e8ba528122f9c43f8beb0af62fc423c87670a46141433f895f27c21f5446a85a103a104ce0e58bf3107e2fa406f867d026651e45f886570d0a2e94a048be717d615ec2c584790a0a1a7c46e8b7e8d3f4b3434f80c1177a09fc9c493de8d7f0c045de413381be2fa45d480cb0e222fc43b38685174a50245f38beb026625544af896103b21b8c5de86b301ca184a34ec5051372279a234c9af08d207dc1108b8288d32e9423480610d0a072ca0489b3137611e438889b5110e1a74352856d0a0a07dc372830116f11a7607086e7138e42543b396bd217111a65d286632822037c4e4868503961feca04856d0d3a1afc4df88870cfa270c218869f08d2271428286e5129e2eec5e1949b27fe50a24e1c5050dca58ac5d18baf175624ec23c84a125ae47e24dfcc0f17fe162c33d8755176e4b344df80c101d209fc9c486128eab141432b883d0ece032caea93cb12be0fc40ec87548d7f1a743428c0d17fa270c4e58bb508621afc234827f17c65d044aa49cb907e14145fe84a108f2194406587d704fe24ec4aa92d71e3626e24e4d47909c1271e0fb8b76938b170c5df49c3844226ca4e0d339126a23fc48b851a937f26cc34f8bca937707dc5c249b98cf6543a4dac1f7171526ce0fb8b8c84ff1944282856f04fd027e217809e935f26bc18689b3182e26bc60289b5176526ce4d78c05060e2f1c1868bb3136606440064909a7be24243a949b5860e57645e349b3aeaa30624d7cc0517de26bc60b81cb1832221cb1589b3176526be4d79387263d26ce18085c3178d024e0e4940f0b16024a4d7c4e1263d26463cb831526d9253e5dd87ff17891f5ebaa8bc88f3b2ddc5bc95d91715091e2268247078e0834ba246e98a0a03a42b9867b29b91b3ebee812f0d9d1b9e06580c916ed1afe06080c9259a2e2a252c67b00150ac64c88be884d752ac3bc93870cde063421a884508a2129413582b0843f1b9c10f44a5831a253c35b84a4823f047c6308123192d047e08f81211b2912963ce86be8947128c25286e88f8750740af89ae8f17524c270471fab261f9c217965d079a1f5c187878a874b162c1d285b2875f42b4144871f075d108e21194528f7f1f8c1ac436588962044a2983c32e450c7e3b3852485631afc3ce831f06ca069c3df93a90f860ac24b9c15f0ffe4a4243dd2b525210e961d289728fc310bc3f39593077a0c643bc876f2daa) (q (ReplayFast.packedGroup 6 0x54ec0ba86310c76193c4278087292e1f4402e856d13da045c4b885af08ee152405a80db008a0f240de464f906249e431d8631089e05d4a9d877f0c9e23a4b738581226e51a493b85ee90bb080c62e484f8406321a327c83124f218c422781752a761dfc474856d04661fdc32748318bfe2632327c3c90f5254341c98391224209441fc86ab01021f8cb2942478882091a2bfc39b127d0a562ff8086848f15fc1724201848e193c324864b04020a540ff8b832ba6300214ac201048e193c3268647052a574c41881ff296e2e2a418c20103e10a5610082470c92193414a966f03fe303214ac6490c9e07fc5c24201864a00cc1008453048e191c94282032f6a56e4427424790ba268c9b181f103fe263c123965904060ac2123c85d134607c405780df064a00cc0ff898f26c6574c1018831048e0ac20f8d3632ba60c940198295071a07c434580ed2a5e037c10181ff10632fcc5ed883117d5268e4d1940d29c24a1431883d3064a00cc22989d583de4de413b49a3864a00cc10095a1134508063f682db2caa08024d1c85d064a00cc229953301be268c2ff89bf83f2080c64049a390ba0c9401984532a66207c4ac80df131b15e40b4c67502d2261a474c1ed11d226fa4c3c203229925660fc82031911252e0ff895890bb0c9442dc307006520c62bc89a28f8f07e461e442583f2310a00cc42500310ec668e85ff1a3d053e21787e710ba18cc42d88310f8e053a0bcc3d3085e210c0bc83b092931f2495b4179863205e44a9813684ef03ac0768276903f0c640ba83bb02f254ec075813703811bd63d582fc8b833734a0e8e328403114cb1e9597040111363d9885a825f2524445812e86af1cfc4c342478fce1ddc217844d06320ef41ab90c10dea17041de83190fce10bc1239608871b19b4464838c8e27252c44588891c351b3e4c68889103d04be4448e3282131c4c5f9888b183503f6bee86cf025e03f408449cf904a57ea4e5c4c5243526fe0f481ed226e522a474d48b00a223a217dc2fb2ca257c22cbc2ad22f107c6229859707be0a0cb7d81f0934b0d1c0ed498997c622145f248258d761adc41249878e6e1eac3d88943a4f602023f0c74710711e2e06089ca88f711ec2d74277826e071a107c9cf12850696b2e87e082d309dca0e4033840600cc0b481a5041e00cc1018169034a067c6a341a586120f4c3c580d503491e2e67f81a513ae358c33c878b1ab215f4a80842d24b21f6c6b08d5b01be22142ff89a48f170c243c5487dae9227523c5d40d034b07e4625416982d20c240d2420f83f2311a0d2c03303fe2ee20b4c0330406019e0ff8bbc806705a410181a500ce00cc186887d041e1e2a43ec30d11364e1c3c541a580ce0c340b4803300ce0694107872b84061e2a107c68b08ae2114086c5c50862005c93c96e90802076c20589bf02190696033816904060c346c6878b01b2170c6c2406780ce00cc0b48203034a1e2c43e932d2dce587c99680e3247a0f5c13d873f061e0a34395822d041d21f60198067034a080c0b4878b2b22277a0d2c033033e00cc0338169040634140d296591b16270caec8d84834b34146c6889b0a7a5d546c2406782d200cc0d2887d04061e2cb0f89db265a5b9c1eb827b0e7e0c3c395822d00cd21f60d2803302d2080cb2c86a31b16341447c89c31b0901263da8048834b00cc43e9591089205a4a5d81a503f230cc63488f918c11a7e06480c71a0d0696019887d08920f5cb5a83f9061e0f9c23694bb02d2261c318863b0d3e1cac0d280670e8a1ed43d8915b2915261e019887d08920f5cb5a83f9061e0f9ca5d95b32b22002c0b481ef01ca07e46198c6b1842316c150941d24d21c6243ec16904063634a358d048f1707e462e4033839600ca259d38109665a6a256d6e7130d0f5643e8323ad264b8a019c20302d22744186820302d2274401994b30f162622107c69904bd00ce101816913a211244f283c307aa11b4019820f03fe2f644428bd6841f0f541e189dd041e0c8c01c4033a51e5c44971816700650c8e116822f0026005435d8463064612b2107c74527aa02b42bc87b5041d27960b4820313a2600c4c4c1ff1311278e03c952e93bf07e4635888518d11cae0fc8c20895b0004256822e834b06949ea872a93bb07fc5c949d183fe2f320b4c16913a2275e1e987eb8fd609ea2bfc57f120d1d063a0960e93ab02ec01649d1839605a24a2c1c5262a20da0b4c9d1040607e40b4457f92ea257492f869a82d30c240b443cb87964a14a06814129c2035431889b32d8505a60b483d3128a207c3f3966b0fe6564cb638c7f1902597463e97d50afe30dc070847901961ecc844494587a65404a0680d5113a264c4a295d91c012516a808993281a5d5444e427d928a1a6a0b4c1691912275417f822b190631b4a0e89fd114609f49ef8c7e84fb08ac636941d13fa228c3ff87970af203a411986b1190209f463e49d5a8d630da0b4c3d32a02503406a89d502d238024eac7db2a8250341e9950101aa1f6c00581412b8218c493c894502825704318842d24b25034bec87db2a02002c1e980d52c4e15e41ff869b20a217fc30285b91bb525164ce899f13ea27a4a0e89451b55274e2ff86051bb52746184820303f227440ff8b7f17e659bc38949d1861207fc5bf8bf309d60364a358ba892df25bc0e9c66d25d2) (ReplayFast.packedGroup 6 0x7e40b48579040230cc2e88037040630dca598c4308360f5c1d88407859230e20b4c1f90af205a401b8201296611242e8868d07ae0c1c18796b500660fe420683e708da0b0c164824f07630f5c24485810e8a1b242a3424f98de313499e8217049d0b2632686750c0a000c4a4869a858731e462b870118590a66635844907ae0c1c18796b518b230bc1fc821707ce31ec127c39d047209520b4c57904021cac4ac841703f20a6401b8665040605a40ba83c924f218e4127823282d319340b480b50c0a27e4bde89e90b02147a14cc037301e07e4427424f838a17dc09c41ab83da07a431c80ed01d6081c2a081bf0382093c00a81aa827321b409c81c0850b18e40f7408793ce27d44a04043881e193a01bc299008600dc1d982c1010e587c16183b10d4615fc2a482850592106c2b843b1acb235cc69c84170d46101a164c3b1059115fe1018de48533021c021803705825964100829885930b2468e44079be615c46e640878586010c01b82c1278e057499680e52c3e0eccb2c86a303ea00cc04385ff0cea19242bc8695080d021e2ff8675006619242bc8695010e35ba2b8c39b1381101e324869b010e26a46998deb1b8e24e42bf42c3ab4200da160c16b13850a161018d5a806f0b0c0218285006e067c10182c08587010c01b819f040637d2160cd5b28d63472142c579006e010c0b581c303ea080412397a9050a0b0414c841b05220b0c33b869b0406101c18383b08a9358ac68943b1ac560ec2203c16b060e3792161c99d133e27d44f4941d10aa370c3b38d12858300dc0218201048e070c0fa816b0af25ea40e18677052217044ff897504061a6c18397f4853334246ca962b1b390a167198d3b2c563882123c16b08a6210ca7f866f053210d409a95ef055a1a3a01bc043048e0b0420382c3006e07d402195392a660fdcaf686332a8656cc3ef80330cf243143fb887113f227a4a4b8284827f005409f8303880612fa142c201040635842e187a2806f15e42ff80330cf2192434d8087133a27d4a0e803724f205d4227953b079218c44e395ed25620fe41818285072100de6a980371a2d0b0e02182c10dba54e416144078582091c2038043038607d42ff84530c920a4410194bb04fb19e42bc827c852349e40ba83c9052218c409f889f03b9139e1e4975c880f010c0e182c383ea162c2ff82470cf2192447082c28583010c336816b058254e4a99974907ee07841c0806f2b6626d41bd42c18582010c1238203033e07d42ff816b006615e4181c6790c92021c174c2351ac10b0629e804282d75d8c08a816d0c0e05aa08ac45310da07b409a80170c720452123c04305d2080c12395b32a72070c6f68d251ac61b7447c8e00848f080c174804303ea19d42ff83030066091c324857905821a6c043899f1c02351471488f5082e0a8406582b9042e0c3c67e4247808607d4a7f81170b1617fc33a86490af21a6c123899e8607162c2ff86750c9215e434d899d133e23d412d82c3080e021c7008d451c520c0c20b80cb0a0a33f410b82b907e20fcc4dc4407840234346cc82c91b4d0ba6021866d05d256cc1b7d5392a66070cba483f7069307841c089b52ef90ba610081f50cee17fc10182e90a7a19dc0fa85ff006615240cf8e0085d3217c2038d8d0a923802160c5491afd0a4693c817506dd091e12d8290806f192401b85710592091a01bcdc9006e371a123c2351bad08ce1238c88816b3224a0e8c6c808707e411987c70086325c4df962b016908ce0fc82e9006608cc9e3815d265a039422b83b300865f2416083492b22002c33a86950a9232721a4d3c702ba0eccb0f80df130e139c33a959d1306228449089a11332253434d42e9ab4208ce11987c703f2329c30589be846707e40218203069200cc11985a7089256cc1608c99195a15f433c82e88b4f2564123cc3728d6312a119c3490066080c02197c9040219d42ff8233106256442d382470c1a51ac62b48318bfe19d441842338bfe19d4119434983860d2418380de8693010cbe482030386114c1608677060e08ce10088310b1603844ac8c370af220fc065850504661a6c0b487ff0ff22674a9d817512c224b4072875710f20d24736483198c231fc2bc80872b22327234ac5ff0ae2141434d899d12c225e42b396492b39193e1cd844685d356cc04395911955091e61d89ab1861010e02186492f6a56444df404383f20804021868b265a587c1d980e50c9e318c61e8c731942105c4df83150cea5644652883d048e1a5407195a10f1a3144150844105d20a347ab4247987a541c9908c510af21e3415082468c9f010c9e3815d08ae0ecc160864f001619d4acd87f72b3a22844d088908c9f115c9e3868b108a19acad082132c22236a160c5ff0582037a021c043194e26fc61e860ba8d60c1c62840b5ab223292021c201016a1124ad982c10c1654ec18396e72e920564021460bab6652cc005860b060e19d44a089ff12ea2242305d5b32966002c33a82010b4f31ac65985498af2021a160c5ff2b72002a06dd591001502d61008959016a037ca9c81c301b6182cbde96e72e9205642dc831081b754cc21c83f702ee54e4100885d0cf252c442794970fa2021c4f389ed0ada27d44b888710fee43142d386ad058216242d785b308ee045c2018548816b080442e89590cf217fc2c5883124f2))) (q (ReplayFast.packedGroup 6 0x1aac182895901be07e463687ff0c9642bc8368825045d1aae0fc850526c6070c06f80cb05661a643488693094a0f2418289bf0c96162c355875f29a239c49e546aba4f218c495f83f92ed113d604380db084a256444481f918fe5d54625442583fe13d4212830d120913d618380db010e07fc0fc842512962e0cbaa8b78884b56440924087824a036ca59878912b22224043829b83f230da043c1250426036ca5987d90f0a603c3bf886107ee4d8ca9980df12b222243c487c907f21a6419281f9137e0a6c11386ab060a0204bdd80870d0e160463697bd05864a7ca14429b98960a84074874d0fee1ffc63683e7079205d414d412581b604940fc86ce824b036c363830d09ea109444281248d8f07fc4c244f5882e036c18783d7060e07e427a870105421124b5a83f907ce11b4363844104720e7477683f50e7632ca351d7ad1a351a1e1e4820d2b95190e41a840a8c4f0674412883688fb11f4444888b1bad122644e88890c4d0fa63a285810c2212241f484f700ea0e043f788192e41189e6f6888b1c51185e11c839d20e9182e3cb84e28bbf39344ec8ee489eb315c4428c58890f121c1b2c0230c2d0cc61e4820d106d005e21896a50b8a005c32140db81b609ec3df95a12cfe276c13d873f01b61ccc19080e30f32566c38d868b0d46112c42283250d1a1a6418681cb2bc6588c99696a507ae08cc0098023017a0c3c146891502b208b4a6d825f000e1914198867103f618fc99e80a7242e40dc2659238822320441e1844b06ca514cb10926081b70c9406d82032b42566c07184572cb21e349b193c70b56587ca99811101be13d40fc8c6d186e312c0c6844105421ba463f4027aa3e1f2401340db81b6072a271c0e90542116e416862681b70c9406d830507b21d1c1da800b2cfe1a2cacd80e308ae0c844ed9623278e4cb43fb878d0616138c0ae80e505f210dc16095130c161a6434b867508b50bc691994510d860bc229fc74707b202842dc8837038a050c9b89315033a07ec3ad44e384f61d1c1ec80a103f606643ad43b5901e20da06dc0db05fe545c188406580ca1e6427186870e8a1cfc1da853e83f71adc2c0874081b7002cb0f80db0d2e1a64bdd93c7265a5684acd80e302ba03943fb878d03f6453433a81f90bbe312a0fdc88b03f6213a2cac39d0b29036e19280da8f0f417c9eb81dc81b72114ad0827b08ae4f1c35d85ab01b6102c2188310867f105c10b83ab067d16d623c895512da09fca6c85b48ba7085c2e9477ba906567239dc217054220f42208315073a535c42694e48bbf0c541ce85df28c50a6e1c8839307f2092c14d4731a132073c88645d3862a0e742e94703976e22145da4701985a221461746c798f6221463c45a79746169c5db46c1a5ae4e8c03d81e88d5f26ec44d468f87a61c0a327c58b094209fca1e97a68bbf247448f88a31302177a190c3212b35192e61b8c5d042e308a013c40f254653fc0608117004d192620b88e68c1b23f4384445b9116116c30684a10bc654d42b4460d9c0e35a44978d2a8c17254433a860b12fe228c360856909423762305c9d30cea178cace84a11bb5093e12795128b4f2e9c4c88b8e808301042d343e18ec60f8200ccbc117962f2400c8ba28c0f0c0401b45c18fbe358c2208db48a7f203c29f80648b4f103ca4c42c98cee0b22055c73b015512363a2848c89271994249421f8cfa1f0a006d59100190656227821e8173065405c457f8d12224a17dc2fb29d10e36ae9838c8aeb109c4b745718ca61e1a2a4c5790125074e21381d28a8f1ef4049420b8d6e082a28fc0331a9511c6159803685530c9401940d381a60aa210fc3bb08e100fe01f821e8a33085c839450b924e1deca68905f2e0512a64918c708157204c25480ab09f90b0e20b82170585139e4d882b8880f050c2c7824f0d5d0ec6a0e87c928750b262ba897c85870e74ba14087986e021c62e41698b6e4abc19e4087b01a308a01bc087006e05a4119c3d7033105a604384570d1600dc0b48731010e0b24100843702d200dc16197490466566a164c0870a3200da161d32d010d09f6a89816b2c4508ce22b88450d8e491c07141998f1e09ea0b4d5a1010d036e0ba9718810f021c0b495b301b505a601b808701be12ac0fc8203038608ca092c1f9188902d60bb86650b1e1a240cc850b1399021e1618169010e02d4164803724b20fe4b1a83f70286544c9d694a709ce0a640ae82032f56343c13e83150c0a049468c839d0b7232d2164c037275a08041018d048587021c05a8169040200dca5393ad0586050c27382032f560b246d9962b1b550b26a89814324b20fdc1fc96350532057433493ad294e507418a89f9024a27a41cc839d038e4de40f78639217e171c12787c901322cb466c42c384063614b158d8a8533100c0f4424f828619a485f85c70fd25fca0b4c037010e4eb40b482031a4905a60438037294e02d49d682031bda58ac70040b5806e1e4c043c57903f202d40b48c3b188a192c1278201186600dca5783d71886106c0438406849f080c61b40b583f200dc0b482010d1a02d422494af07ae202c14c8307061e5ad401983f9081a0f9c23682c30592093c043c449060e0c3c1eb96b507f20f9c20698130f92021c42940b582d200dc05a884f040658ac63f40b5a8461d7c252820318fe02d406587c482d3) (q (ReplayFast.packedGroup 6 0x37b4019857d0335021e03580db03fe0434062881d010e321a062c0db021a07fc035868d018a4c7ca59830708522e0c1548033061a038448286e7061e2dd4bb68518818b01ac01b830d00d600dc06d810d0e1a01ac01b80c501b619e42bc86e50c3a08d2062c2ff01be036c08685ff018a26fa086c1ff039a043409f829b060e2f22086c1cd00d600dc186806b006e036496597a905fe19e4bfa8deb021a15f417441cd839a121c29e81cd03fe0ac45de830109c10ac60e681ff05da0ac45f442ed839a07fc03580d905ab51ac4c742b180d6170a14dc1ff00d60a6c06c946b17690a6e0ff806b0b39078e03d807f25c5043603581a9006d036e08481ff021a256406d8b8c821b07fc084806b021a078c700410d80d60434a49803701650436084806b021a2fca0a3c3c902ea04e60a38138853303acb7d42958e720a0cb7d8184851315e46b0819b1ab50a1620d8445133a267c4fa89e910e621c442988550f2a1e443fc87cf05d9093e0ba8734841f56cc2ba4201889219b421392b325d2266c25941e3810e306a0e6c06b021b4e1c01b410980d604241008301021a00ca054c81101510426101806b039a0434084872b03c600dc4e841e3a65a03949e3815d021a00cc22b868b021201ac06c82ff086206a40ff80df0cee19042a38bd10d2a2f4a0e6c10d02125964395417d87f205f2086c10d02124d8c101810d00d6042401b961f265a038c18597bb2b361fdc3c695a101ca45340fc8c4b0b2a08e4171419b8cea01ac14a410d821a072a09fc1ff17e104be03581ff0562263a092c3fb22f1043622b868b064a2114035803703520432057c06b015e0bfc01b41098396036e0358087861a00da035c087040601aa043c1092cde021a035c06b0602036c14d8109010e1f9cb3581ff0fe6036c0fc8c7f19022dfc06583d303aa053cb6380df0fee274c3278c7c80d701ac0194087840601ac04380db021200cc18081ff179a091c0fc81248213036c043806b0066114c35781f902121b3c1e9940d06025384942863113a9049606d806b18ba222463540a988a242b41d782892c061e643a395fb0151036e035885a8187066c2c0854c810f01acad0803280d7036c04380c300d602cc084c1ff021101ae043832500d64e1c1238203010e01ac95180c129fe045ca55875f2a3e1f249c3853d0dba529c06186990d221a4c34b80db2a7254ec06f85c1024a0c54097883f027e07340f18d1d0b1603a42828ea32795078e20b97a4839b0e946ad413f907e356468d84170c1504be6b18d250c9237b2092cd4d1b56343cbaa8db480d7030c04386990d2e036c192868d040601ac22981c3052206a40b580df08fa264c24483150196049470087ff08860734097864f0e261d1408a815d0ef60e64313411588a6045409f81e8839b0c940a1951302c65c1cbf2905f0e860a641ce821722ae001c8c181b90f6a1c1c8a541258186036c043806b0352264c0b584890196141434c868d0ece57549f0895f0fa2076409782bd02c61d0a035c0c301b6021c107812505fe036406f8489049211f4035812b8f2e4f7c4b3977280d7036c06182031632380434b8087024a092423e85c101b21224965812f05fe037c21885c5041e1a643488693064a1a34404806b0e861d1c1ec853f0e260bc42c38497090101ae28287d1083620f418a858b04720e7403583f12b321af449089630b2a0db42ec81e280d70e7411c8505062a18ac498871902560734481890711fe246c4ae85b50b2a0db403581e284930f24a9d927902ea5d243188161a4b65dec233412581b6030c10782030d32264c20b82a1024a170423e831502c220fc074879708b5058e1ec925902861e4ca8983f7038e495c9bc8285049d058606180db024a11f418a82030b82083c4c982a1082e021c34c86931c02058409787d12d821224336831107b2058c005953306f61bc41fb809502fb0e040f0416381b6021c061820f1326049423e82031c020a843498699082e170418a8161025e1f44b6084890cda0c441ec8747101220f434b83250ba2162c29f871305e2058c45988f312da16cc2d7811708ee0774060810305720cbc16a416392c2505c316875682c320f43c995130912030418f412581b6030c10789930542105c1018699079254ec0ba844f01ca0494700883f088a1d3443387f7128e138a092c0c301b649e431880872a765d240be80df089e05d41e48993041e1a443498697064a57642448793025e162c3e881250a7e1c4c250816107f209241c883810fee4a6cbd381172d6e25ea0b0c58b03be078408b83810b66278c4b6839312f221ba092c3110187021c06180b3010e109c06d81ff0186514c1878307064a262446088c3088208e41ce830d08da5e6c38184170542085c77283f50e76306a061c19f010d02ce1b284f2810f1a4c34b80db024a021c212936312b2222427a81f9186e31fc52982ff0602144c27c80c501be312c3e48631137e49e463680c3138a1ffc2ca8161123a141c15180e70165030e21280db12b222240fc9363024a13d461b84f90c6249e463680c5137e144c3e4830118960bfc06f8a53010e31fc3498697018627140b0c7ff062a162c222839d0b2a4db43bd89190f221e540b1816104b6265423d44f581b610944ac8889107e4d8c04381250d2e0c9415980e103f231fc06584f50386) (ReplayFast.packedGroup 6 0x21c6b8951304fa271a043c019107a1f4432982c11ada5b04a5683f10d39005e22b868b108a005cacd4067803200d40cf8d5f004e587c93c8d7d0ce6221c1248d032c5635b43c9810d1ae21fdc94e9496806b006401380c5026a019c01a80c3010e1e4c7188dcb017f221c0214087887a02fc00c841b1baa389c7188d43062a050c04340c3803200d403380c5004e030c33e8887008654c468a40c38032009c062813500ce00d43e880c32ec6194c2cd843d033e106c425883d064a17440998dd51a860c5407482a106220f643a3853f05e2386430084a10c5643648ea81172e9249dc94d849b00de0e02061c06b017f221c021812a80d7006471396cf1a8500d600c8067026a03140138325031610c406c92cb0b8a030c4438dd51c4e38c407486570a0a15cc3e880350c6218d431b806b02e605b409680bf08ce07940ed840b036e1f0400b8832806b162c33d843103be00d408b87091216244c4b0891712d2158c0b0899880d7006401381352596031403380d90186221c71887d10b16389c2b985050cae03a433d8dd5064a04cc218883d0c6618c431a863703d65d2409783d919f601ac4858709022e100c0ed412f83d6162c33d8325025e12fc08b87091216244c4b0892d12d2158c76681618baa16ca097d2cb08ce499403781bc806b0064218925b03be030408b8709121624444898961116a25a42b18103006a16ca061c0190186010c9438e30818700640978dd480cf006409a80c5004e113c0ba953b24f20f243d480e50c6218ec339824902de1e4c08687f7102a090c03388871c62162c3e8865302c24df425f854f0186045c23b8e190b6e180425087f082c30f24a9d81752ef5019e00c80671c62088c69b4067803210f41669497074e279c4f789f503ae526c67d8d4300ce0582086d2790c620f24a9d8175089e04320b7c019004e031409a824924f219cc31883c92a7605d422795ed138e0fe4a8984bf07ce56541c88117046e1fdc0b78161110e389caec8d4282df0064b458e3082c300642c5949700ba279c30089f5038a526c0508e18826b00640628027064a174442282c12c3e4f1c996868b08ae038c13d815d02da0394b11878d10821aecacd95130b321fdc00b86450c8e04d470e95d91a6d04d600c843d107a162c3e8813505425b04866824d1b8904d600c843d1a2a34c44cc867b0dd2141448f83f1125504ae00c8dc511f23452062c019033e009c19280c51bfe04d46d887ff0256348409fc2a111bd04ae00c80d9025637a209ac019033e0c9401380c51bfe113c0ba953b24f20f2407286312e92058469082a10e9a1fdc086c24f0722278c1fc937d03c1031600c819f108a0b04b0f868b08ae37a4acd95d9002e3482057c019015e37fa013c2210032009c6bd94ff294e4a8c08b8d71018256446af853d270e547ca558d6d0dba1f243af86512a76527c3068d50804f088400c80c5021a009c71d81351a820a8409f866d01d21d343fb87ff1ba6113c0ba83c9049e0e440b789e302f904fe00c80c5021a009c71d81352dba350209ac0190cfa20fc06c92cb1c4a38bc2c5865127be5b6c282896307e222ea013c0190ba2210c337843529fe529c95181350a7a547ca5593872bda1f6423a953b0b321914339813f033637140138d30833700643cb97552db6141469b8d1507e21944234413f80324e1c6a180271ba904be2e18dc4821b0064062843d064a2114160961f2cb21a2c22b8e2501c61e3443186e9002e0a846a040c580320314086819f1bf9043600c95911bfe14f49c381099bd25d5469040af815e51ac69040af8032036405740c58032155cb2c8dfc815f170c6f44087854220f432b876701965b0437190b70f9223ec31685b10b9501ae47f892d07e21c62033c117065e1e2c0ee4037803200da023c0191982340ca528d50806f15ac68a403385421d3200cc20303f200dc00c8033060e07fc5bc8109171a01ac186946b120900ce00c803726c5006600c830703fe006401b808700d600cc0f88299179a019c0fa8689030224ec06b929b094e011c5f5848d05922f9a033c03700d6006401981f1179a03645d4866d0af2114c04385d103362fac1f48be70d8212841828b970f0e02b410b808f1fbd00ce01b8019010e212c180812e803300dc043806703fe0aa4425806b0066006406c92b30cda0344974820f0402002c0ad81e3015e2e8c1f4830f30062efc5c8850b0942200a057c0af00d600cc00c884b041e002c06c810929920c3cc01839928d6169a057c0192566034433692e9055208040ad81e30212083c425800b00d62f2ca6483e9061e2f945ff8ba108da08e425091ac803300cc4258109015e002c2a4819b018a2f0cc10830d01820062062c0af1096002c213806b033603143349821061a5324af6876925c5031660088f9061a2eba033c03700ce04340ff8037018a01ac16a410d806e031403580d903fe13aa062c10903fe2fca01bc06b006e0c3403586070189036e22981e903da03ac07686390c621722062c57900d600dc04380c501b631fc3c18c4b0212322442582ff001619d4529864d08e200cc142819b0d3626fc30297bd0c22028c29681b5012e18ec286872281b7021c062806b189604242e18c88818b01ac01b81a900d600dc06c92cb10960bfc00580c5006615e4144819b0b863792062c1091bea))))) (q (q (q (ReplayFast.packedGroup 6 0x2eca2d2c0191a05167600c8bc68b3300646bd457d803232ba2bcc019111915d600c8d508ad7006463b45578032360a2a4c0191b89151e00c8dbc8a7f00646d8452d8032374a292c0191ba9146600c8e0c8a1b0064605450b8032372a283c0191be113d600c8d7089e7006470844eb803232a2270c0191bed081600c8204897f00645f744b380322c2a255c0191bf9126e00c8de8891b00646ef44898032342a243c0191b2d120600c8bd488fb00646cd447b8032362223ac0191b4511c600c8da488a30064608443980322f82215c0191831109600c8b88880f006460b440380322fea1fac0191a290f9e00c8d408797006469843b5803234821d7c0191a6d0e9600c8b9c872700646644391803233021b7c01919790db600c8cd086cb006466b4349803233e218fc01918810c6e00c8c848607006465842ff80323242178c01919350bb600c8c6685d7006465142e9803233ea16ac01918550b2600c8cea8583006467142b7803235b215ac01918a90ac600c8d76855300646af429b8032385a148c0191bfd0a2600c8e26850b00646be427d8032350a126c0191c31092600c8e04848f00646c942438032359a11ac0191a5108be64380c91bd508662b985771915083e33192850155030e94280c28407125c462804b1f3d07fe0ff8c1d0196309a0ffc0c7019232e20fcc20d049d07c640293de83c700646af81f718a9077600c8c7703ee36c20e6c0192f0d06f6ad096e682e319ec2c586010be105ae00c97508287006465881f71bfd02560b08027079e08640a081f5063653842e280cf08ce05c404a81bc825f006468a87ff1a7902ae0b080530cda009c1b781f480a7009c0fa85cd0032014c0328161004e07d46908d891bd237f40558df10286101c2dc817d026502ae00c8dfd0ece58a438a40538032019401381f502c219bc39e80532a7e504440080ab07b2161c0b58dde806b009c0fa9539006a54ca032c02703ea173401381f5025e0584a8b8065136a0ed2097c02703ea0584a9c953303865d241fb812f0cda0d22097c161004e07d40e1953307ee54e407284ab02ee550c0d495ed0c661ab442387f7039a04bc092801903ba221c71395d91af9077600c8e251c765d546bd412f803257ac09741cd8032550c1cc965b036f02841bd41a982c2009c21581f4824b00644a740ab815606ca016c66d070200b409281e0833f00646908dfd1bd257646af419b80323484b7a8dfc832714dc462417d80323484bc18d8882df0064bb0416b803234846c48cd71bd2085c2bd800682c30c340614135a112427c26990a081870c0400c843124b2009c0fa80c30fee203c2d28817044254e40bb95332e92039421c816107320f640b1816b082a04d43a188871afa36947188dd50c321f4418a890b0676045c181416b803235ec71d964b2d15058e00c8d5f1b6237fc0d78cd682c3009c0fa80c3056e54e4ba484312cca5df4518846724b618cc18588471dce5b1a097c12f026b105422f893513ea59a400c8d7d1b4a38c49438dd4825f00646bd8e3b289e3892095c887250d030e01386c503e9009e0138141002e0f4c06194e1281a4a143188453136607ba013c221004d04360c98dd880d710ec09640278032005c03583071b120434ad08da5110e009c6d1410d80d6005c00c81a902d6091c6858d972c56368a035c017060e006400b806b107a212c20d812b021a04bc44380c32b425cb46ea8d4302d60c5471386570ece032caea85050ae604cc2928955042e0fc44dc874302c638c2099d5d52b865b4a097c10d025601ac00b816b00320c04ad0812f1b8a010c713412f803258ac68a80431a8504b620d845f290a188415a412b803201ac00b80c31a4204ac0b58de8825700643b380cb2de61f2408a8cd7057a23ec49995d4822b0f643f0410d8522005a06ac74503f6067205fd6c70b0d021e20d86570ece5b041f588aa80d7006400b85d10316021c43280bf081e01ac1488dd3062a0e6c3ff81a902d6114c6a08e25019615cc06a8cf9042e042400385870e8a04540ae817302da266448c891b11ea24344fd94c105720cdcbb987c9053e1e34b63882f03721c1c98a914b05fa13f42d48283091e38ba084c927045e27649ea905f300e20948498fa720f20bac85940d5860a005a05fc0191bfa005c05f8db101863484a55853d0ebe37a406594ff022e0c143ce40c38602005a05fc0191bfa547ca5581b30fc61dbc39b8330810f006400b806b2b4238ea035c017004f06a412340178442006401380170a3e0f4ca80940d250a35ec6b686310c8e49e41e580d52c8e35446af8d031afa1ffcaf584150ece19f4443979d10e1005e0cf8087002e0f4ca0694e101aa4a1431886472c8e02fc061806b0f92599ca33406b882a01ac443812b018b5a8442940c3803250340848dfe817f0064a0695011c4a3504baa8e3a802f006404380271b12005c6d280bf1b46221c061946b1a15030e00c80d90b86365a05fc019004e021c00b8da50cfa529c9c3853d0336365a00bc0192cb20b0400b8da31b2e57646854087a992006401392792c3e043431887f7250a362421e80191b4a19f4074879710ea27f493388a3219a4f7cbbb8d0a80cf0064afc403587ee57b2013c2210032009c01a819f1abe019c6a88087017e35f2043c019006a019c1928027265a1a2c22b80171a06) (q (ReplayFast.packedGroup 6 0x6052230c4612206443c269910c88c3118488b84bb2211118626384bd220d112e12e87d287470e8c1d48556884f11ec255850708c214fa142c285055211141484285887e10f414243e5811e02341d24121824211f21eac0c90196000a1e8d76d0472085c832419d83fa4c7c0ce8092879b15f40f98406878315ac0f98438872f04440f983a487230c0c0f9842a870f574c98f4385aa0202aa1a8cde5019232021a5c1f70ad5049609283b4863f181c2be42f385e6471c8e484d923950bce17991d9099e478a179c4d3099a476a172c3b3263d0b861c59121110509861708fb321ae098486742e185c23eac1318fa885c309bc170426984d246ac130916c84d309bc1349146856f09c4261903c8563001cbf897751fed09c610f823309b21304813423389ba136c4e5407f80fe0e5c40d9450843f22c4bd984df0992484a100c3f72c9d03de100855501ee1b7a105c53f0522214428342018aaa080426884b9204d080680c84c523ed079e1c294d283a7245c2ca41bd8fda60520d0c58b043d05160a283d0833b5a941c6416783e6000e18f868500060c940b38b7702e230dc35286a10b0a197461c8c3d02aa183c0468123061e02b47e2417183a6059e18f81672a722e94ad88633108d059e0ce8c45063e1a140b886a130021984621888702ce30da0b8cc3f063e5154001819d07ca27e44f487111886525cc008c3c8007068461b819d188a0c7c61989251886221c8bf8685281230f40b881bd187e000c0ce8c45289a30c40e181d28007194c0ce8c45110e27e44f496710006074e0fe8b76837b30d4329819d188a221c1f280c513f622843eb800316ed05c618f8685281230cc4929455104605c20d0c309186506760e5959b0fee038c3c6831f300230f422b868503da05740f780e52a6630fca3e86a50cbe15b461d85050cf6159c5d2896518722284b1c40038f921f4461983d300065b1c61c417198860c7c3428c3f187a2ddc3018167186e162c5d294c7187230ec23c817103963114443821f186a0ef422783192faa07b4a73838682e3310c61b8c33086e1b5417c88871889059e61e8c3f0b160c7c44094c70e220c240ae8c3b174a310c619865118721f4430084790b5e25b44bc8170808f0c1c0234111804a0b52085d06120b609c47c9410991a2233c0eb890f09cd011e012804681ab4e0c1e083f90a51011e18685a5056a0c3c1c883090a3e085c08480470416112c088968503e616741eb95b90b3204cc15b8233051a5c6c99680d52f3e3f940de963a82130ad40f995b30b39011e18783090212514c1e183f90a52011a084c51f061a169415a841d061e0e442ba8109296652bc15b85d309e904262ba851f062a0c3c1c8839d05620a143ff830d0b4a085c15a80c7083a166432d81f30b3a04241eb846b20ce457c07097f929f2042c455915d104a209c3af819d1fca1644ab9410b87ae0c3418783910f92604c02487b1109a456c8a7404987ae20e2023c2b503e6167201cc6d3018e327a016c39f062a1f44a254025805a0094ad981d301261a240d085dd2a8618541868307061e0adc2cc84f50b4a032c3b380390612147a01cc123008d00b616c802502ce112434481ed034256cc21396e72bc6588c05d81db03c24e0431b82f308c90096224861503ea009ca648307061a0b94aef95e30d1600942ce842b003204fc2d34025804a0b94224830703ea009ca6495df2bc6079c31892e902160c341a884272bde00b403e92b107aa1854c01830f073208041a580390a4a11ca01cc08b00723eec7f780f900910d2e1a58786840318541878307079a149404582008a4b03a41c8420181d2109c224830f03ea009ca6482e52bbe0c3418395e30c6257bc974810b2dbe0d4495883d50c2a169418482010a3e4f5c1f48217003e090a1e6d8030732109c2248615061e07d401394c905ca577c18683072bc618c4af794b3004a079c974810b06a200b403e96df25620f541e685b908e6022c7d785250ffe08e47dc84a1105220ac12185351f6d14960fa802729920b94aef830d06a2112418395e30c624ba495883d5084e57bc30a84a10612151c308820088e70db43138390879b3eac046808b02020b042c090d4804b07d401394c905ca577c1868351060e112430a84272bc618c434581e725624ba4af7828507aa042c01680e900fa0c3c2ec802505d10c8e2ce842b28d6169a172d2e301ca4f1c1868307299207d4013861505ca0c8c2ce842b003200cc2d342e5884e4b8c186844903da18c4af680e5278e0c1ca6481f5004e1854292857507ea1e5c2e282a105ca241c4ae83090d6208041f48546864707d40af92e308920c1c0f6863125624df403c832301ca4f1c424830d29921854c01830f073211cc313839101160f341c885a527ae147c10b8fce88e7176423982e88c4f1ffc3cb874d07d64dba239c08b1fa10d46a6481f5004e1124213877313364b8c40381ec853b036498f4145a78e115c0a281b508e616ac4ed83512e360a72310c581091918661b281f705a9183615482390a7d181e18d888706050b1e3bb8435058e4a8a111c67f0445006600c89368c0b0064b9d45ff80321fea2f8c0190e09176600c86f28127006404940cd803203322eac0192cb5173600c972c8b930064b3945c580325afa2dcc0192c9516d600c93588b63006457545a78032) (ReplayFast.packedGroup 6 0x10b4b5180f30a7e0aa40e58291097e19a4283866d02d207ac272815d030a138418587d70ffe0d944c1892106e505a614282a9052212fc24d81e50f2e4f7c10588a309c227f443a87f70d59051621696a301e60aa40e5829103de5a94ba4840108ce102c0ed8343068a1c942b987970da20c2c3d385c923bd03ce22788bd03da05fc200404f885a031424d8453060224ec0f681ef076a057407280eb0a0a15ccaea80cb068e26949f0895526f61f244b08917009e5bbcb9b835d07320ef4434886706260dc429f407388fa02aa017c631005e14fc022d279263d00be18d86470c6218cc255931f008a166c332868f093601cc01787f72b36431414887ff09c101ce332868f08f60c5424d8421039220f41ec830b022a06641da87c9052252b422189e712520c1415082a8805f11ec18a831b01924c7c06283610842072441e84b30baa03cc154950708a6070c14881ed03de138422185050ae605740b680e506e20a0c48c891d005e255c44b88bb1146527c0ec87510b1a1d5c2b385630ec6511c039893c81e70d94062836105b2165448e88a30236149c1ba4045a63e12ac18d86710a0e0d8421086470c6603cc270858b008a0e641e9847b062a04a43e883dd1226243c4b488d313da16dc2d981d10e2a11dc30080c10ebe18842a540458c660d8407984e10c62011415480e902d20c2c1da80c702f609ec071959b278e1e343fb815d0c3e051423d417b86c20a443ff811a82d30aa407484e106c20d9411c817b091a12840478169033653a4bf6419b9fea157c7d54169abba05a20bdc74503f620dc13d87f702c505a615480e909c212348d384a121a6049eb73963a808b18cc07984e10c62114c0f681ef02da03ac1418305024e0a3c04e8045091a469c30084a10e61049e318845303de0c141b2893b0c6603cc093816905ea05ea0b4c4e10b0205a424692d701f61804250902482f713843db953d0e8a12342bb84a1011e408a0b4c4e10b0214ec24692d70942023c7ce41278c62114c0f785450a72402413b85d482370a44154816301d20c2c01983b481e712dc86281c32a721fdc0b1884707b206da062c67b0cfe138425b829080bb05a4318931f24f214fc0bd84e1063612ac0cd86710a0e031406080f3018e0ed402e830b08f60d9418082a904721154148827b0b561df2062c6310c8e13842c592790a7e10840e484b30cf6087c148941d0ffe03144fc89fb0f961f3446689e90d7a22840e888550a121d3c093811b0b52128c2ed421f89c2541c13d8457064207ecb11848d094242720cdc1690c624c7c93c853f02f6138418d86470956199424d819b01920c2c1b2821f0522541c996845705f60aa4b11876c843f0324210941d018a27e43e488cd12ae074408b85cb08ee0766282874a82f705a4319931f218a0eccaa181c30fee0a44154816328d60c2c1da416982d202ac239802709c212d40a0866d0bfa05ec233819a82d319b40e582910936066c18085c30551017618a841b0c8e1444332850702521f44a4b858b294627b402e839d121e25c43008168834701ec9be417981d20982085c10b0125054610f827104660adc812410b82aa068a043c0ab039a02ac08580cb02f207dc16a821703b2021c19c857d0ca20bac1a58151057907663e480ab02f207dc16a82170196076415e96d30ebe15f415386470bdd0766055810b02f207dc16a8217082e144415980e1019623dc0ec834b121e0bac1998337062a0fb42b5433385aa085c28882b301c2032c19943ed8792550c93c8e7b1cf2037c3399614867302ac085817903ee0b5410b80870afa0ce4153c0ab02f207dc16a8217082e032cb6482a705690ce616a8217082e23dc487833905860c4c2b583c92ed214a21a5c8f7121e02ac085817903ee0b5410b834b010e0b0c2be84a50ad50d2e47989170156042c0bc81f705aa085c28882b301c2032c3e483ed20ce0c441e4834b0386036cad080df02ba5cbc0a142a78156042c0bc81f705aa085c06582bd0ebe0a9a199c5ad0b5241b4195908a854f032c20b82b907e60fc41f581c301be14142b9867b28460bac2c589b90faa242c19b85ad298105e615980ab0216032c0be831b0cb20424094850707da02ac18d80cb02160acc0be8659021204a42838117039214440708e73062205e447d81d91266070c06f85050ae619ec099862f0a4212ac2c484770cce171a0bcc2b3015605f4065810b0636196408481290a0e0d9415e96d30ebe508c2554109882e04240e8410b81961444159839902f202ac2ea80e1054e105c25c817d06361964085833303a2416446888cf03ae243c19396d3067a12ac3e484a50a0e5b1c456848d08f241a2199c0cb066604a483885070fca12ac4b996d282170d9419593d727d227649ea85cb021604a428344b982f202ac0ea42a782f202ac0e641d5839a0e9c30c417985660b6c23e81d50c320e840fb81dd05d649e4aa181950ce60a9c0bc858b02d615cc3aa41d58a220acc25c81c303aa067a261c81f032912e615982db0a0e13842c5847d0636072432880cb09721d7c48a8291107e19f42828573279512e615983110196568414885050cfe15cc41f93cb0ece564c255447d804e1f6c06f4473a9c202aa101c0cb018e0bc201cc2b3007104d62bd83d5040604d2235c46b115d11be1ea86a3018e31fa235c46f00aa))) (q (ReplayFast.packedGroup 6 0x6820d4c683108a1be4626945507664cb49e3959b01c660040d094c5191e0394420816d0f1a32342208c8b0cf6536c2c586510a0a19143308c93107a06a410c8963114622ec1f783e307e2116a0d4c6f9189a53141ba8c8a834306846d48547004a31bc0f98bdd0e2236fc224830d298e53acc008d111b6e36044f98db8834311640fe81f717ba31bc1078546831312647eb8496830b10ec21f8dc08047008c216838d2fca26920b8c83d0a0a27c4a56414f88521192067c4570d161e84af140c588420724329883d019214141bf857327961f5446a827880f715ac11c82b480cf4c7c1c3807b0602114c033841503fa067421c868b0d1210ac2288887088e0c142e4406788a610b4425853f005e12fc03383b503c25704329841f0182045c0a5813b0d4e0604436828305221544118818900fa082c3eb81a10f1a25ec17e88f504b60a7c15f884d2a4501de9e38077265901ee98f842d109601ec04981fd005e0784ae0814b033e033c06082a909360e1c0998573018a06149e3829127be0c2c4b583651172022c08140c5909600bc0498551018a2114071959b10ee115c2cf876a818b0a443cb820a80f74c7c1c3884b053a0e341ef88c906a603140fe83b505520a4409982a10f2e1d3410587f700161a240c281eb00f617e2062c4bf085601964438322803f0314032801f019b024c066853d0849033604994b303ee12fa00fc065019a007c0b8830d029d06360c6847b08260bb20c6c40f08320c6a0a7c0cd00ca007c0a7817102c203cc03280cd003e05c40a781610c320c040ee818d056a08e430d8909028506360b081f703c608e430d817b92120a420b8c14f0352053cac880f3010e055e0ab83b482df0ae40b4d41711e5053e38f965d029d057e0a181dd060206bc0f1414faa02186407980e1021e057c18895a102d20f4c0a74169885e0f4c3f381b12b26113418e87b10ae642841b3907704ce41fa0afc1c30621007e0668065296659ac055877f03ba073430c94230f1252c40c682130272057c1fb81430f9254cc06f81690636195400f41698ffe07dc00182c31216245c4bc89992852057417f858111d104e617581f70a0d033603281390199057e0b7831b083211ea0abc1f7000504e6a59853d2cd60f643a387892962063418283f7081a0a1409c856d2a66037c0ee81cd0286078c0bd8315107e07dc3058002828b14fc14882a90ffe5a2a09cc2130fb252c41fb818d0f121dfca5996372a66598441b40cd819a0192079c49b03ee0bc2066c30f019a0e140e687e70229033618583d90e8e5a54187832501560774079849b063603341da85070cb2503c468895b03b209fc23b848d0142251427e40f383ee10ec0b882f101e6050c182975503c503ce17295a101c6037c0f1878d05421ba2032c0c5080e03cc187806481e7031420380f303860b5c013830702d503ce2968349018a101c0798475073a16e4032845907ae0c341f3821704aa15e450188d708b211b41029143018e417c83a406581e612ac032816a81e70c2423e816a818b062c06280f3263e062c059413381d20aa2087c3d504060f2a079c0c503fa12aa062c0c50316036e01283cc81a7009400140cb804a0bb2062c71f03160c342148307296607cc01283c105da0ad400180e105e2032c187811108da0f42027c7bb08cd00b620282f6802b114c01784ab002a02aca99831b09c200b4069849b019215ccad08147009e0a4429f815d0ffe07b40f480db027218e407580ed07b220a410381bf0b8e5cd424190a4809f15cc28280c90cb60724229953309c211ec20d883d2b42051c148853f018a0c5422187ff009e0dc42c48919119a255c0e894410a41034e01684ab002a02ac18d865b0392114ca9984e108f620f4ad08147052214fc18a84430ffe01740ae817302da031402783710b12246c2a089fb01d6165c05b977301a607bc3c68437060a18f432182fc818b0c142ea405d88a606aa027c7ff088619ec1b88919123e246c45d898113f617942ac9772805b11ec25585070fa20054055831b0cb6106c1828301003f11ec09483b502fa031c084940b11a2233c0eb890f064e0cf200ad31f002a0c041da847b097e550c270802d0a0e114c01784ab060a1e1c1b2817d011604cc24d83e9091a1b04056801e805b12ac3e881230ae225dc1808305114e0ed419f8364802b12fc23d853f002a138401685070e165684148402d897e14fc270815f095600b434582910d521ffc48c891f12ae260402783e9093657540a2404f89c219ec24685ff285500b6229802f03da24ec32095df03120ff421884a702b6043c2c997e50a62171a00ac02f0302004c00880150b1e129c0a680510b8d0056229868903de03940f6815d0302004400a84bf08f614fc1cf83150956106c0178507084e194c3e88123005a0cec3af9507018a242c1488961122e110c37588672e6e126c1c0929b2606153c2a585030d7d00be25586310c8e00bc334866d0a0e126c03984bf03960a44027847b0836048c02e80f30a7e00b43b3814586020ed2079d5430602138423f83b480bb141c23d87d1083612fc154805d0a7e550c22784e103da07bcb52952502fe03cc3b383b481e710c4233815703b501760918315073e0cec454890a809f12ac02e802f00e6072c14880c50cda126c31b8631009e067c0a286310c6e) (q (ReplayFast.packedGroup 6 0x5440aa81e32c5600b40e1800b02d6580407995a107a61a3c0a1831f2d8e04e433e81c90f92162c0b84155805a0b9c0b580f30ece58040a8810f05425b5c3e483d32d8d054636583d32faa054408780e1005a0c2403080f3027205ac2bd84790ece42243d9908e82a3000c0fb82e70769053e01c8d3480ff1a7c03f400180020474082852b25e904fe25080608243000c0f985a6821b10e41cd848081fb13fc0a8806081ef13ec07b806081df03f403040b7855207f42ce402d9096007c18c802d085e210c05b82d912a60ef40c187a5008e4c7a05bc44f063200b442180b7076e4c7ca7f834f058d02de227802d016e552408640b7908610bc45e844f005a03bc0f781e90c620b4c05b81e1021b053c98f40efaf5e21f2016c42f108604341dd844f117a54ec0ba80bb2f5e00b4077410d9096007a085c47900c103162f186230bc1026e13996c911ea23b204cd0c91392419a048c3f506de1654244407388b20ad41818003063e088a030c073013212340308de30d06523c0728091021600246f0865b107a0724071878d298a56c43528dd90cba15b46ed8505018a026c6ee40c58b161582030c07301321234c00809900e61234048810b0392376c32a809b1bba19f40048de100c251540d080c52b621a9432f856d1bb204342828d1908d21e5c1808d56818b01cc04c848d0d0a0314ad28dd8818b01cc04c80091bc2376c04d8ddd0b1619f404880c502150186048809900c1026e04c8073091a024403086130c6656c204cc0910216026c090809b0102024404c413583e6024a090c1f3080502fe2f988368137024404d83d708922204ada980102da0c3c18396e7172a58c204dc0b3053620f422494eb048e0244085809b083a072406383d7061e0c1cb5a804705820fe415082170a525b240b481a08167212c2149383003d026e186823481230884039802509190206a63809280e701cc342821b03ee042a039c45903ee0204039810a810307f4201407f87aa318201ac3d5192e031c696400990960024388801e801300d41e28008806b26b403f80090cde1e043bf8035016501fe0048781263e0f243b78779089e05d40fc87a9034e092c1288310801352ac00494790121002609f94ab001201fca598785296204841fc83f707f61edc93d85830102069498f407f935a52ac03f92bf0cc2026c05f87e3026a0cc498f407f813604fc05f87e30102002409a87b729560fe41fb842910b2069498f8155078e0c440c282510b0a01fca0892d682ab0204106824102a9069610683c90d0e05561c7824b062102fe00481350f6e52ac9c79817263e0f2405f409b813652ac3308631135a011204dc00929564afca7883fb0eba18ec0228009257e0fec04d4135827e52ac004873f0f6a1cdc3a38081135a0c4409a82810cc24bdc3ae413f8fb2089431985ee826b0c44157875d0c760112090c7370e7e002410994b10fb20fec4a1409b8eba18ec35040098f561e9c4258543003e52ac0048091861a06bc27c40098f5a150c425801f034a1b3404894ab001204841e488390fc6102441b94510f1a0bbc0d487f7035608343ac809b135a0c4204dc15101060484185828b0136436c93b97c705e603841978135090d00262a194ab0f5a0244425801f0d9a0bbc0048305061e0c2c1e38839106e1f8c3fb881728a2083409f8759263e0544041809b24ee5f1c070813501e500263d694ab0122212c2a1801f0d9a0694177878d02aa10241e48839106e06a43fb9451035605449ee800908c106ae123824d0a32042c2798243027e19fc22280e90a2e1e24124415582aa02b40d583e51f8a3f0c26c8fc68357100c04cc1f3021502464258543003e1b343d681ab113213dcbe294ab0132122c3f1835901220f2498f40998a861eb40d588991096007c36684f72f8a13fc24e81ad29661e240d48099062104860908425090204a428641218c0a048417641ab9096150c00f87ad0e3a06cc0d594b30f121dfc3c282130cd61f640d4808106221d641e3854d106e5fe440b93548357150c38e81b31096007c0d587e306b21de42f781af8c6201120d5c71d1096150c00f86cd0f5a06ac0d687d9035202040d7883707860f1c1888433036208541be8379055506c643d898a835f205c43d86c8835b212c2a1801f0a2620bc41c9817041a0f1c3cd83108357212c2a1801f0ede157410681ac827f090c11a813f049906a63f188b6830b1cdc40a879f04a21c9a085c2ff02161c44649410b835606bc0c28c7d061e0bfc05686a50b0606a40d083c33002042a0d4c2ff036232540d58c5f035e2e040d48c8f0e16600464641b185fe1a0c0d78b810356317c20d81a9191e168ca0481a1191a1b6c18a839f0ae21f44a4441af835e061463e82ff0d4a0c1c1868583189a000cbaa8c8a835706141848c7c8353061463e82ff2a860684ad9868129861a8432f830d061e0c246458003184a317c36d83d50ece52920c2c84b08b24a2c0d480612a860ecca9c81c32a6606840c28c9501ca211c62683ff110e51aca26858f187227e45008c8d08aa27a449c8653250e08e4b38845f18be30943e4839913c106a6647845905fe01840d58887035232520d5c45900c206ac0d7cc9503520bfa0d5c45900c20bfc34292790342212c94581ab07423094ad88647076204520d5c45900c20bfc3429279088e) (ReplayFast.packedGroup 6 0x5ba01bc047061e0c34024836f0542001c00b803308360c9441e800d296656cc05d8111001600dc2f881c90cb6031c22094172ea60ca446589011232074408b851b05d21ffc45f83d72e5501260038033002e011c006830d060e0c3c10b95b301a6196c1eb80bb08da00dc1ce82392342012406a80f701ff1fdc097959b04f903de11c839d233a0c540c5841b0b2a467c48c8827121a46548cb83dd067616d41d78117039e463c0d0907500a258c206ac239073a106c3af87a7122a215c8cd827d13ce219c0e94049a3421f2442691990f62012205dc307061e0352003c025002e00cc20d8325008e00341868307061e11241cb81cb0722111407b8121042e001c2c087ad0f6602b404780ff01763f6a07fc32b20be08b446c96e481773fa47f38fef3046219c4148fec800f011c09083972f3e001c07f80f901760f0408483c301310426084846328a5042600381011fb503de41e83ab0b4e109415080c70cb60ca2019c3090065032e8c980ff20e900ce01980cb090100ce1868047001a52cc183830f05ce0e4c24495b3001600cc07b84710b4203542ab40f7801a011c1868489054252ccad9800b01ee0c1c224868b2b36038c48a96230e361e6431f981302ad00ce187800d061a0b9c0238489054252ccad9800b01ee5e7c1c98307006611c417c971b2c3e276c231825e8067003402382e7061a1224a5995b3001603a4150803303061fdc2fd813e81ef15b42c0828d08e203a406dc13f030502ee15080ff01f20ae4a798718816751ac1814017861e0c1c00694b301b6035400f400d81760094183830f0012003400f857d01aa04d2006c30f060e0c3401280e1002e0f5405d8047061202cc00682050ece1b8c47d89330a46161c85187b12142081c84f400d8176011c0128017061a003407b815101260f340f995d9000503de00680bb004a0c1c18780f7003e03541e640f7861e0c1c186802501c2005c1ea80bb008e02cc3a296cf0f92604c41c882f01260f0c3fb80f7019707cc06540f78dc623cc48b83970b2a0f02059c36f02ce122404983d701aa11b430b83f4801b02ec023830d002e009400680b3012607cc0019755060502ee3528017061a009407083d5023e220434295b508920c1c18787b52bc65b9c05d812702123e8c07b8f95021e098cab88f9681ef0cac11680f706823e62093c307002e0c340128711061e04a40f98127012504a60018c1f2bb230b2093d5b5060e5b9cba49801089253ac0ac8585061e0f5cb18411fab6a0c1c187812681ef3e6c07b87b50b0a3e8c13381af023e3e5a07bcf9b1f3e14547d287b11f4603dc13383771f2d047e1bb8f9c821f3e641368fa282132e9404740359f56030c8684017804a005c049830f006a07cc6134035802e024c0878533006a005c049808b021203a408188a5025100d6084830d002e024c0f980030542043c3888c9d061e0c1cada928f2dce5d24342808b01d203fc094890104b6047c2c287ad0f661ed41468c9f088a1e5ca35867f030653748269047036e1874314884d035e50242d78034823f024cacf865d02a63f0c184811e825304241868017012607cc00182a1060e043cada96e70892220434280e9061e0efca7e8c71193e108c2f6828d2e360b84116838304bd043e0f982f0802f009408480e9061a005c1e58151090e105c18782c9042e0a8408796c911e623fc38c94fd0a92587c144401782120c341878017033607fc1878c27061a03845d28307300256d444087112b6605b422486c119d25b9c00594eb172a04fc662812920b9066e0848017174a0c34183830f011e5154c0095b511021c44ad9816d08921b0423680e52dce002c5ca963b027e03847e08f9d0336073c11c84a8830753f43cb890712ba060a00bc663002e069a084c3070212009462741a7a82207d2084c135060e0c3468080c7008e0c3c65f9455300211246a78d6b29d619546a4821702520e74084417d8d5a504202dd4110c661ab49fe805a82bf1a042fa86330d4105160dc80c30d0a07b4229926d024f2e9409340c3879201761eb80c306220f4c1eb81a701860ed40dc8399015611ec0be80870936007c18d80c70cb60424094805d0a0d030e18083d30376069c1eb847b062a007c425802f01860c6c106860d055206e41cc93c70522057c0a287530fee037c4809771121a0f7428341bb834e0f5c29f41a783761164027821303b9013e22c8473034e009c942940d01be18cc3188151096a013a109c213041a11640dc93c703ee050c10a804301be54e40e180e503c601ec22a421583ee0f4c176421388b2007c443821307a6069c0a1421383724f1a106c3d307ae0d940d3861880c31354030420b89ae0182103c4d300c1023e04780608113022403042058ade0182101c4d100c107ee26d806083f3182403041e58c0201820edc4cb00c1075e2648060836f131c03041b3898a01820d8c4c100c106be25e8060835b12ec03041ab89be01820d4c4dd00c1064626c8060829f1b4c0a74023803a008a006c1910019069e22c80aa802f0b6400b41a59aaa1702089c5eb0225027e04f802c8343154c2c84185883e0aea0c1c5690c4a1592086c3a3021905c6307806082d3037ca78800a811b023403041578aee01820aac6b100c105460a8802d004e002ca7095390386271a0a8c2e702ae00b4173816b01e6)))) (q (q (ReplayFast.packedGroup 6 0xb3422f850d126a0c444fa8453053219fc439949b0f1a007432081df04b21a240ad952f00310076049829907f20fec00e815b094e035c1c0818128e605fc00c401d88a6007400880ed2e0221b2026c053004a0134951802f01160782026c02500a6026c25f804d086a022e21680150621013601280530316022c01680fb004612ac026806702a60c42045c02500a604d41884053844203640128129012607f4088843100a64e1c99693c7005e20ea029c221004a04bc094830101b2024c04581fd00a504a60128128825f088406c802506ca07f4049812988fa0582029c053021e05bc306412783e607f463f40378e1e00da090d40528a101ce43f85bd00371adc039801b25a5043681f81b3243904264de9451110503f607e8109036e076c81f4109a05206ac90e40ff8e5e20bc258882510fd03f6822924103ae489205fc0b3207e406c1039044816702cc90281ab241502ce1058061248102a610181fb240901ee4ec8293139e4b02039c6b90922143a020c6310c6602fa001c00d263e02cc1768041265a0394b0f856b01520ad4039800301c6566c185878d0fee0b542ca807b05c5010605482b5001a01cc001831b06060c2c00482d5063e0102059c00d06364c7c05482b5087a01cc001802d061615f416a8195082a15ac1d080b306060c7c3fe40b3815201ccaf380028153049c039c00d06360acc059856b01fa0bb401680a9263e0eec0ba844f2a760394bd7807300bb03ac02e40a9816615ac05494a1056902a616c80b30ad603f417683bd015103f6059856b2cfe0034004831f0afa0c6c181843f064a02cc2b582b3263e54ec0728073060a051c0ea82cd05d502ce1b0801f001a0c6c20882b3263e02cc16a83a101fe0424181844709d6070c07e4109801a0c6c9e3932d02ba039416f95a1056903fe425800d063e568418840b3860a0ad4006884b056603fc21b82f9001a02ca07fc00d263e0f6442587eb01670c7c05940fd81660ad2074c10d021212fa050c79701d25dcc4b38154810f21940e58076810300242034077810210aa029c5730935012600680f3001a014c027807701fa18642ea801f010e002406481cd03ee077400a83150ae6183402480a1021e04e40a2819881fb021c027800d00a601dc0fb8120810f013c00680530e8a021a050c745009e597c280942700c60ac2043c07705e2021c00182d506360bb41d38573060203fc09884b7265a0bec190807b01fa05148c9407782a2186411581dd01420c6c1d08076814303cc30c815103ee03242b98301032a183408784570d164cb417d962320ed01de0a880f30c3215cc180819501fe01ec99682fb0252464a029c00d263d013e00680a10b0a1604097807703fa024c0298141009d01de0b38077026b002400a407780ee024c2b68365011604d40b7c13300ee02dc049849b089e046408880c12c46040c34588b311520a420b3c077012600b421680fb095600bc0a5813b00ce0784227831902a60464b11863d2785054e227828310da07bc31e819680ef01dc029412f814216142c0931f0c3204bc0a981510602065409a41538c32048400f884b002a04d6306828d021d048698f8121039a0634079831b0cb203240e4850509661864022961f2a8618c4339814301be20fc18081e3021e07c49ef96db047a08ec4b182a5054613e446688bb095607442c683e0825f16042c280f3263e02840fb812f023e021c001412f8b0a1604079830103ee0a3407fc0ff00120c7a094c3d3263d049e180800282430ed4043849a823f054498f40a18b02161408f830f0e924c7c050980507b220dc0e293151019046624d83b50232067c154826b2eaa0a4208fc0090b0a1604185830f023e0c140cf411f8b021614185830f023207f4049411982a2014a088c1fd263e496c951802e821f126c0bd82a88213043429f839f08f503fe15a85c3060503ee0fe931f005e570207bcc81021631fa073d04b040e408206dd01d040e411a06ad043209606dc81740d3817642a484d81ad211902ee05d908b035e426205dc1b7040e421a013c02703e9025604a809b815650340a8409987b20512048c2910ffe14fa02ec137038206fc1dd83cf00b901de016802f25090126a0592a707b9011e34092f4806f01a41b593f2806704fc84b40178542055c06d400d801a531c003c00d061a0c3c023801700660c940038037009201dc1f582a12b6602ec06980ff07ea02441ce82391232247448688f107ba09cc1d780830c22023a03bc007017601da03ed5dd04a601f40e24077809200dc0198325061a0c1c187802508da01dc0e4807b0bbe3b9407d905f1ce901de00395b30092005c019841b107a011c186807707ea03fc2208315299a165203bc025009200dc00b8033083620f4023830700ee01ec2b58441062a0e74a0b975311d623cc48082732d9203c41df4077801a0c1c2249611004a00dc00b8033083620f402380c7057223cc47d941711a6502c2858665013217143458077051a2454278962309250266186800d061e00cc19280170836011c41e8037018e0ae4479941711f6234ca05850b2ede196c0e885b111ee23bc47f8049000e0ca44948275062e0cb40c2875f0eca1d840d086b5011e026c11d811901ce0f5c04c8fda809300dc00380170066106c41e8047061a0c3c1b782a1017604441b681c9018e) (q (ReplayFast.packedGroup 6 0x28605091d2814746f487782dd249902868e2820723a1027e2e788e3048902761039228813747240db91c4812f06bc0d69244812b06dc906402d80a616ea001c02d0005016e02d80028123057c001408f82fa000a023c0470005022e0de8002805300a400140878312000a042c46b00050206ad8800280fb086c001407b895e000a03bc221000501d6c0a800280df6004001406ba24e000a033d41100050196a61800280c750240014061a25e000a02ecba50005014e34080028093197400140438d0a000a01ac58300050096352800280471a8400140218cc6000a00fc65f00050076889800280331adc9a04017a8f2000a00ac4fd01dd001e3b8823f1cb9000e003801d0012007c0128365002e006498f80210086175400a860d000601241884003803e00941b280170012007400c931f0086005430685d50042000c0618023009e140430884ff00c6123c24d94270562032408080f91f2e4d8401a4023803e009400c931f0186002400e8043002a005c1b2808f00a6276ca3a837702ca008a029c01f004a0d940478019263e030c00b8009003a010c00a860d004212ac7fd8ff90322081c7fb8ff30afe1ecc14680630016400c7fe8fd901222134800882911b9012603e9195232e01240478207036e06447f8918f2322464c03a84828093013c0659193059e0b4416580f91fca437404b8a30808700643f683d305b60524114963110420122010c01d003e006498f874500421fb41e982db029208a4b184021804a1cfc13d801f00324c7c00b83650012007400a80210c1a024408780b50015009601281fd03ee010c0558002804b01740fb847d0005008605580250005007e0298017003e0174030853f08f6072c010406180a607f4021405d870e0072012c0150049014e00e81150fda02ac001874707b220dc3fb878f060a09ec012c01703ee046a010c36100a6000c01280e9003a20f4004804308360c540fe8015052202dc0d280212ef2002c14b80b9076a055c271405383e6010e0038017019a021c215801f0872024c25f801d110e199402985a700ce1204074806b008607dc3e4800b0006498c344813d029a0a541914053853a024a019c5070d0a56940198df50cfe141c1078c810e2237cc32d805302ae51546d686851bca0d4428295b10c66184c6f7813f0ffe02846ad84530d6607b4072815d0ac6258c4b2896b12ae228445c81d9018a018408140338a0e014c10784b728fa37bc32f83510065014e5d285068067038c3d685070df21a0c2e884570212588c0ab8032809b5c3c969404583560184906402f81ce410a016c0ff3031008e01084e1027e40aa010c2910f2e0aa200bd67f004621ac00b81750792051ca9d9279038a070431c86310c7617dc0378027022e00340a1828503c600bc465800303ee00240b5865b0042032406380f3076a0c2c3c180a3014d005e006931f003200940048305016e005c25f80930856020406c8064802f00640118025060a21ac0fa81fd052200b409980170616046200bc0d907d2005c092402d804a02ba011c007003b008c00e847b005a07f4240401d805a013425f8507008a550c06f8009095615c44b688ff263e0064182801d05220c2c15496c507690136016801d263e07f400c80930856020414e8887060a0c8a022c02d0046007400f8045009a173407481fd060210ac28684390b4e221c3e8812c809b02dc0fe842b0a1a04ac21c4045803e106c011802d01d2007428382910a7e12fc3e88443062a048c19d890b11fe258402282a902661e5c9ef90cd09360a741da4045803e212c00a402d804602ac001801d0272050c0fb802d026a05d4a9d80ab2e925b9c0ac83c9038100be3cb80450ce627d447f88750ea61fdc11b824e805b02ac0168619000607dc0e6801f03ba17544258315002a0f74154860d2cf6242a016c0ab000607dc0e6830b076a031ca0588cb11fe000c0fb830b076a0c14b6282a880470074011800302864c7c0fb802d079e00bc22780852c9a05d4b5387f7055208dcb45402f805a0c14011931f005a0f3c0178747106d00be011800303ee00743fb811a805b008c00181f7263e0074261802d01be02440b18023263e007409c8003005e047c26181f70c3200b406f83d301220ed40638453009a05cc029805d038e09dc2978137009e165c3da86c1032603ba02ec3d3036a01ec1ad83630fba0d5c41b405382da05cc22983d3104a4c541c58053036a01ec1ad83630fba209c11382fd01d60a0c4e4809d009602ec0f2813f2435014e22981c704ee04dcb0382ad0dea3f92026c45303d203b402e402f80464c7c185802f06020652017c023263e0c2c00181f7003a00b406f80910602058a016c1770386058c3fb85f907a60dec242883680470064185802d0032025401184ab00ce00b400c8095097e03ec09d814b085a00bc0f083b902a603440cf40238032025401681fd0126036420388c900460ee4033401d83964f1c996800d009a02acb3f801f1096000c34584572b42566caf18113017a00740fb802e809b4cb49e38457013e0034345959b01c6568408980cf2c4602f400e802f033a07dca708002803b21143458644803308840268053004a026c0fe80810126021c03b8887003210b4011806707be054c1914019804a026c0438077087e221c049866d0b4e10441d28481074e) (ReplayFast.packedGroup 5 0x1adc03787f480070f2400e801b004a00240058027006a223c00f800f0006125a007c82f023a0f641e9801100a20154383813f003200a400781ab244245ac88691a90db200acac3400f9fbe003c7ce8021205900a6887916d2136489c010c335198a0324610401984d2006200fc06f06d1007604c8025006a20e400e804b28ed007600d91a70136007c22e801d244602748fc401d812e007200fc01b001a20e43e488370fee0024005808100de191c09f801b004a002c019858b03ca469c0418027006a15b479b91f5021603dc6f5867b0bb625ec4bf87ad04b61af445a921f0b66156c0e78102803b0254904401b82ee017402d81c500ba0f4c029807d00c6024404781bf1026013200cc6ef1fbd003e7e28fc7036e3f02000c00f003200040d981d72461000600c8001001e48540fd810c803300040079029206a06c4086400f80021ed407e4001800211dc05f98090e2e0d7c97080f500ce008400f80dc8003006c000802d003a4e7c0148019237a082402f803104ba02241088265020a015c37d839500ea447485892332746157c4de94510dfa44fc87780a3001e0dac08380b1013d00c69cf91bd003e49040fd92370a5600fc0078031274605a42eb913e80631c3c2e880530c8a17a489f836b00d2239488a8997031e0e2488e91dd249d0066014801b000200b4c0492e100220064be740298036000490580293011006e000802d003a004c90587b5015247fa009c88f00a6006c043801300224b4c03686b7092a16ec042402d9ede3c9c3768030803b000480d90450dda1c5c00e9585093100763768e5f30124b8400893410033011c295801c80031ca400c901b1cbe40fc0c89035006e413c8ee8fc9005a007c295803f273e003c7fe80450ba2014c0008645042217a42f38fd4805b1bdc1b4849900260044447806d005900de81f8191206a397c01b800f09da00fc390945100364b4c0088086807f007c2958120806f40fc0c890351cbe1ca43dc803f003e14ac9cf8ffd008a174402980010c8a08442f480371fa901160b493a30bae3f5201fce5f0e5204747f385bf0b364e7c108803f1f92223c029801a80330064022401b80e622b200cc1a9035648c400c888f0abe14dc87580f1215500660d581a924623d740298001230209bc00c80490b1e1914295801b0932004c008806c803316fc9cf91b7032642ac02985d11eba007c2958645280a17a4007913b06d601a44729115031e03c488c90eb00aa00641af40458e5202ca01bc7b9006d00be0178045248a082c904409b81360282057c1f303fa312a055c1fd2f99029e8ee81c68137026c8f181ad2395026e24f81af0135))) (q (ReplayFast.packedGroup 4 0x3740c997f300f61bdc9d989ae801f03840a7801080170a3400180350036024a003c04f006a1ed400288870f660004426800d0006024c00c81f901be05c414687ad273e001c06d800f0022037407082cb06020c2c0d181870016004c00dc1f3185d004e0fc80df02e20eb422589af00260f6c103834f01163fec16e8d74801f00340018093029e00e4180830b001e0eb400986e1007a1474143941a802740647f9901f200a098c7ee834d0eea22541ed400f985e03246764007a73e004c72e8e610ee2001cb7e86ff0dae1cb437b89b72fe64b9410e8010800b0014007802e8033003414680352086006c00e846f029e221c004801907aa031c64e401d8036013c3d98001001a000c01a8093003a047480b851d024d007618583010566006c02787b300021ed481e86d70f5a410437f80351fc600ec00e96e7134e452c9cf8079002a1ebc12b401d8f66006c060820100d5006e3d690411cb600343d98043000600d40498fa101ba038416582c506020b3c1858a311f62006c12981e725f9006e7fc82dd015d00661ea8d3280233e8c7d08e43036e081c7ce80131f35003e00980d48017391401a804f002613a47d68fb3040e3ec2001c05d004a1ed400d801d000620dc41c9451014e0052001c01d003600241e98003002a5144919882f0d86) (q (ReplayFast.packedGroup 3 0x23403b804f00061ed40068001015a4f241458305061612b4001804f006a231c0218093004607ac0358061009201c427783ff089e016405283550ee601049fe80d3013611bc1d4807e8003013c01a87b50006024c00081fd001a000c04980050022038400b81f3190d0016004822e800300d40018093001a0064027817103f2037c000800500ca0d42002c001001a013c0018035012600640fc80df0f661ed400880dd01c20b2c1678301061628c40c3825303e6308c0bc8c4a8003013c01a87b5000a1ecc000884d001a000c049801903f2037c1468887000e005400783010616002c00980ab0021004e0278035023a) (ReplayFast.packedGroup 0 0x4a013c00180350126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40778 : (runProg 6 (evenMask 217) (s40778,get4 s40778 0) p40778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h79 h80 h88 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3020 u60 60),Z6816,(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z3886,(R Z7747 u128 128),(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),Z5022,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z5752,Z2244,Z2244⟩⟩,⟨⟨(R u65 Z130 65),(R Z3261 u128 128),(R Z6985 u108 108),(R u65 Z130 65)⟩,⟨(R u88 Z1022 88),Z4267,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1734,Z5141,Z1734,Z1734⟩,⟨(R u109 Z2409 109),Z6068,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3538,(R Z7247 u128 128),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4527,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1870 u108 108),Z5422,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2577 49),Z6444,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3722,(R Z7547 u108 108),(R u79 Z551 79)⟩,⟨Z1395,Z4911,Z1395,Z1395⟩,⟨(R u120 Z2068 120),Z5588,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2775 120),Z6684,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3043,(R Z6847 u128 128),(R u65 Z27 65)⟩,⟨Z920,Z4082,(R Z7779 u108 108),Z920⟩,⟨(R u29 Z1510 29),Z5075,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z5801,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z187,Z3333,Z7010,Z187⟩,⟨(R u29 Z1044 29),Z4319,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1770 39),Z5172,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6140,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z472,Z3579,Z7312,Z472⟩,⟨(R u93 Z1293 93),Z4556,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,Z5459,Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R Z6541 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3760,(R Z7587 u128 128),(R u16 Z576 16)⟩,⟨Z1418,Z4951,Z1418,Z1418⟩,⟨Z2146,Z5641,Z2146,Z2146⟩,⟨(R u120 Z2822 120),(R Z6724 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 (R u29 Z3124 29) 45),(R Z6865 u108 108),(R u1 Z44 1)⟩,⟨Z959,Z4120,(R Z7818 u108 108),Z959⟩,⟨(R u29 Z1564 29),Z5097,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z5922,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3417,Z7057,Z247⟩,⟨(R Z1121 u24 24),Z4402,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1823,Z5335,Z1823,Z1823⟩,⟨(R u113 Z2511 113),Z6216,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z497,Z3635,Z7390,Z497⟩,⟨Z1335,Z4603,Z1335,Z1335⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨(R u120 Z2666 120),Z6592,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3813,(R Z7622 u128 128),(R (R Z614 u80 80) u108 108)⟩,⟨Z1445,Z4970,Z1445,Z1445⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z6755,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3208 u128 128),Z6911,(R u1 Z92 1)⟩,⟨Z992,Z4154,Z992,Z992⟩,⟨(R u88 Z1637 88),Z5118,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3498,(R Z7130 u108 108),(R Z297 u72 72)⟩,⟨(R Z1170 u24 24),Z4471,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1840,Z5376,Z1840,Z1840⟩,⟨(R u49 Z2528 49),Z6288,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z528,Z3680,(R Z7521 u128 128),Z528⟩,⟨Z1360,Z4691,Z1360,Z1360⟩,⟨(R u39 Z1998 39),Z5540,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2743,(R Z6641 u108 108),Z2743,Z2743⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z3861,(R Z7711 u128 128),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1471 29),Z4997,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2213,Z5715,Z2213,Z2213⟩,⟨Z2979,Z6798,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3028 124),Z6831,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4052,(R (R Z7753 u108 108) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z5028,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2251,Z5760,Z2251,Z2251⟩⟩,⟨⟨Z157,Z3274,Z6993,Z157⟩,⟨(R u88 Z1026 88),Z4278,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1749,Z5147,Z1749,Z1749⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6080,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z429,Z3543,Z7251,Z429⟩,⟨(R u88 Z1238 88),Z4532,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5436,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2587 49),Z6500,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z562,Z3729,Z7554,Z562⟩,⟨Z1403,Z4916,Z1403,Z1403⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨Z2780,(R Z6700 u128 128),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3082 124),Z6851,(R u65 Z31 65)⟩,⟨Z926,Z4087,(R Z7786 u128 128),Z926⟩,⟨(R u93 Z1530 93),Z5082,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),Z5816,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z191,Z3351,(R Z7016 u108 108),Z191⟩,⟨(R u93 Z1076 93),Z4343,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5178,Z1799,Z1799⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z478,Z3589,(R Z7352 u128 128),Z478⟩,⟨Z1310,Z4566,Z1310,Z1310⟩,⟨Z1950,Z5468,Z1950,Z1950⟩,⟨Z2628,Z6556,Z2628,Z2628⟩⟩,⟨⟨Z580,Z3764,(R Z7598 u108 108),Z580⟩,⟨Z1425,Z4955,Z1425,Z1425⟩,⟨Z2152,Z5653,Z2152,Z2152⟩,⟨(R u120 Z2872 120),Z6734,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3151 93) 109),Z6871,(R u65 Z64 65)⟩,⟨Z970,Z4134,(R (R Z7829 u108 108) u128 128),Z970⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5103,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2330 45),Z5968,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3430,Z7084,(R u8 Z262 8)⟩,⟨(R u88 Z1132 88),Z4426,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1827,Z5347,Z1827,Z1827⟩,⟨(R u113 Z2515 113),(R Z6232 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z501,Z3642,Z7493,Z501⟩,⟨Z1345,Z4651,Z1345,Z1345⟩,⟨Z1972,Z5512,Z1972,Z1972⟩,⟨(R u120 Z2673 120),(R Z6601 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3830,(R Z7690 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),Z4977,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2185 u108 108),Z5679,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3220,Z6949,(R u1 Z102 1)⟩,⟨Z999,Z4167,Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5125,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),Z6032,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3506,(R Z7152 u108 108),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u88 Z1175 88),Z4491,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1850,Z5383,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z6397 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z536,Z3686,Z7531,Z536⟩,⟨Z1370,Z4706,Z1370,Z1370⟩,⟨(R u39 Z2002 39),Z5549,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2755 u56 56),(R (R Z6649 u108 108) u128 128),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z3874,(R Z7722 u128 128),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1475 29),Z5003,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2230,Z5720,Z2230,Z2230⟩,⟨(R u124 Z2986 124),Z6802,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3032 124),(R Z6838 u128 128),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4067,(R Z7769 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5042,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2260,Z5774,Z2260,Z2260⟩⟩,⟨⟨Z161,Z3318,Z6997,Z161⟩,⟨Z1030,Z4289,Z1030,Z1030⟩,⟨Z1755,Z5152,Z1755,Z1755⟩,⟨(R u16 Z2445 16),Z6096,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3568,(R Z7264 u128 128),(R u65 Z446 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4536,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1924,Z5444,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z568,Z3735,Z7579,Z568⟩,⟨Z1409,Z4938,Z1409,Z1409⟩,⟨(R u109 Z2115 109),Z5611,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,(R Z6712 u128 128),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u124 Z3100 124) u128 128),(R Z6856 u108 108),(R u1 Z36 1)⟩,⟨Z932,Z4102,(R Z7798 u108 108),Z932⟩,⟨(R u93 Z1534 93),Z5088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z5846,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3366,Z7022,(R u1 Z195 1)⟩,⟨Z1091,Z4352,Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5186,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),Z6172,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z483,Z3595,(R Z7363 u108 108),Z483⟩,⟨Z1322,Z4572,Z1322,Z1322⟩,⟨Z1957,Z5476,Z1957,Z1957⟩,⟨(R Z2652 u60 60),(R Z6565 u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z3773,Z7606,(R u16 Z584 16)⟩,⟨(R Z1437 u60 60),Z4960,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2158,Z5658,Z2158,Z2158⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6741 u108 108),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3180,Z6876,(R u65 Z68 65)⟩,⟨Z980,Z4143,Z7835,Z980⟩,⟨(R u93 Z1592 93),Z5108,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z5988,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3455,Z7096,Z282⟩,⟨(R u88 Z1137 88),Z4435,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1831,Z5358,Z1831,Z1831⟩,⟨(R u113 Z2519 113),Z6256,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z506,Z3651,Z7498,Z506⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨Z1976,Z5527,Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z6616,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z696,Z3847,(R Z7698 u108 108),Z696⟩,⟨(R u124 Z1454 124),Z4982,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3234,Z6956,(R u65 Z116 65)⟩,⟨Z1009,Z4182,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5129,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2381,Z6045,Z2381,Z2381⟩⟩,⟨⟨(R u8 Z354 8),Z3512,Z7165,(R u8 Z354 8)⟩,⟨(R u88 Z1181 88),Z4496,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1857,Z5401,Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z542,Z3710,(R Z7539 u108 108),Z542⟩,⟨Z1383,Z4731,Z1383,Z1383⟩,⟨(R u39 Z2032 39),Z5567,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2763 120),Z6660,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3878,(R Z7731 u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1480 29),Z5010,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2235,Z5733,Z2235,Z2235⟩,⟨Z2990,Z6807,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3037,Z6842,(R u65 Z23 65)⟩,⟨Z898,Z4075,(R Z7775 u128 128),Z898⟩,⟨(R u29 Z1506 29),Z5050,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2268 u60 60),Z5782,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z177,Z3324,(R Z7002 u108 108),Z177⟩,⟨(R u88 Z1034 88),Z4295,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1761,Z5159,Z1761,Z1761⟩,⟨(R u16 Z2455 16),Z6120,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z465,Z3574,(R Z7273 u108 108),Z465⟩,⟨(R u93 Z1281 93),Z4549,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,Z5454,Z1940,Z1940⟩,⟨(R u113 Z2605 113),(R Z6532 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3741,Z7583,(R u16 Z572 16)⟩,⟨Z1413,Z4943,Z1413,Z1413⟩,⟨Z2133,Z5624,Z2133,Z2133⟩,⟨(R u120 Z2815 120),Z6720,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6861,(R u1 Z40 1)⟩,⟨Z941,Z4115,Z7805,Z941⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z5862,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3399,(R Z7030 u128 128),(R u65 Z227 65)⟩,⟨(R Z1116 u24 24),Z4379,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1819,Z5318,Z1819,Z1819⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3619,(R Z7376 u128 128),Z489⟩,⟨Z1329,Z4587,Z1329,Z1329⟩,⟨Z1964,Z5492,Z1964,Z1964⟩,⟨(R u120 Z2660 120),(R Z6576 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z599,Z3797,(R Z7615 u108 108),Z599⟩,⟨Z1441,Z4966,Z1441,Z1441⟩,⟨Z2162,Z5665,Z2162,Z2162⟩,⟨(R u49 Z2895 49),Z6746,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z88,Z3203,Z6903,Z88⟩,⟨Z986,Z4148,Z986,Z986⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u45 Z2338 45),(R Z6001 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z293,Z3488,Z7119,Z293⟩,⟨Z1148,Z4451,Z1148,Z1148⟩,⟨Z1835,Z5371,Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z510,Z3674,Z7516,Z510⟩,⟨Z1356,Z4674,Z1356,Z1356⟩,⟨(R u39 Z1989 39),Z5533,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2719 113),(R Z6628 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z717,Z3854,(R Z7705 u108 108),Z717⟩,⟨(R u124 Z1459 124),Z4990,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2209,Z5708,Z2209,Z2209⟩,⟨(R u124 Z2973 124),Z6793,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3255,Z6969,(R u65 Z126 65)⟩,⟨Z1017,Z4254,Z1017,Z1017⟩,⟨Z1723,Z5136,Z1723,Z1723⟩,⟨(R u45 Z2385 45),Z6057,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3531,Z7219,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1190,Z4518,Z1190,Z1190⟩,⟨(R Z1866 u108 108),Z5410,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z546,Z3716,Z7543,Z546⟩,⟨Z1389,Z4907,Z1389,Z1389⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5575,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2771 120),Z6676,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z3882,(R Z7740 u128 128),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1485 93),Z5015,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),Z5741,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,(R Z6811 u108 108),Z3011,Z3011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3021 u60 60),(R Z6817 u128 128),(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z3892,(R Z7748 u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1492 93),Z5023,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,Z5754,Z2246,Z2246⟩⟩,⟨⟨Z141,Z3263,Z6989,Z141⟩,⟨Z1023,Z4270,Z1023,Z1023⟩,⟨Z1735,Z5142,Z1735,Z1735⟩,⟨(R u109 Z2411 109),Z6071,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3539,Z7248,(R (R u8 Z376 8) u24 24)⟩,⟨(R u88 Z1232 88),Z4528,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z6445 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3724,(R Z7550 u108 108),(R u79 Z555 79)⟩,⟨Z1396,Z4912,Z1396,Z1396⟩,⟨(R u120 Z2070 120),Z5593,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2776 120),(R Z6688 u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3045,Z6848,(R u65 Z28 65)⟩,⟨Z923,Z4083,(R (R Z7781 u108 108) u128 128),Z923⟩,⟨(R u93 Z1527 93),Z5077,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z5802,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3335,Z7011,(R Z188 u72 72)⟩,⟨(R u29 Z1056 29),Z4326,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1782 39),Z5173,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6141 u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z475,Z3581,Z7323,Z475⟩,⟨Z1304,Z4562,Z1304,Z1304⟩,⟨Z1947,Z5462,Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z6544 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3761,Z7588,(R u16 Z577 16)⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨Z2147,Z5645,Z2147,Z2147⟩,⟨(R Z2839 u103 103),Z6725,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u93 Z3141 93) 109),(R (R Z6868 u108 108) u128 128),(R u1 Z45 1)⟩,⟨Z960,Z4126,(R Z7819 u108 108),Z960⟩,⟨(R u29 Z1566 29),Z5100,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3418,Z7060,(R u8 Z251 8)⟩,⟨(R u88 Z1122 88),Z4403,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1824,Z5342,Z1824,Z1824⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z498,Z3637,Z7490,Z498⟩,⟨Z1336,Z4604,Z1336,Z1336⟩,⟨Z1969,Z5502,Z1969,Z1969⟩,⟨(R u124 Z2669 124),Z6596,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z615 u108 108),Z3814,Z7625,(R Z615 u108 108)⟩,⟨(R u124 Z1446 124),Z4972,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2182,Z5673,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6756,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3209,Z6913,(R u1 Z99 1)⟩,⟨Z993,Z4155,Z993,Z993⟩,⟨(R u88 Z1643 88),Z5120,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2359 109),Z6020,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3500,(R Z7144 u128 128),(R Z299 u72 72)⟩,⟨(R Z1171 u24 24),Z4474,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1845,Z5377,Z1845,Z1845⟩,⟨(R u49 Z2529 49),(R Z6292 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z532,Z3682,Z7522,Z532⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨(R u39 Z1999 39),Z5541,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2751,(R Z6644 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R Z722 u77 77),Z3866,(R Z7712 u108 108),(R Z722 u77 77)⟩,⟨(R u29 Z1472 29),Z5000,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2214,Z5716,Z2214,Z2214⟩,⟨(R u124 Z2983 124),(R Z6799 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3029 124),(R Z6832 u108 108),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4058,Z7754,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5037,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2253,Z5768,Z2253,Z2253⟩⟩,⟨⟨(R u8 Z158 8),Z3280,(R Z6994 u108 108),(R u8 Z158 8)⟩,⟨(R u88 Z1027 88),Z4280,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1750,Z5148,Z1750,Z1750⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6084,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3563,Z7257,(R u65 Z434 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4533,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u109 Z1905 109),Z5438,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6504,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z565,Z3730,(R Z7556 u128 128),Z565⟩,⟨Z1406,Z4919,Z1406,Z1406⟩,⟨(R u45 Z2084 45),Z5606,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6704,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3087 124),Z6852,(R u65 Z32 65)⟩,⟨Z927,Z4094,Z7789,Z927⟩,⟨(R u93 Z1531 93),Z5083,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2308 45),Z5838,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3352,(R Z7017 u108 108),(R Z192 u72 72)⟩,⟨(R u93 Z1077 93),Z4347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5181,Z1800,Z1800⟩,⟨(R u49 Z2492 49),Z6160,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z479,Z3591,Z7353,Z479⟩,⟨Z1315,Z4567,Z1315,Z1315⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R (R Z2649 u56 56) u60 60),Z6560,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z581,Z3765,Z7599,Z581⟩,⟨Z1427,Z4956,Z1427,Z1427⟩,⟨Z2154,Z5654,Z2154,Z2154⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6735,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3158,(R Z6873 u128 128),(R u65 Z65 65)⟩,⟨Z971,Z4135,(R (R Z7831 u108 108) u128 128),Z971⟩,⟨(R u93 Z1583 93),Z5104,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),Z5976,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3451,Z7087,(R u8 Z263 8)⟩,⟨(R u88 Z1133 88),Z4427,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z502,Z3644,(R Z7494 u108 108),Z502⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨Z1973,Z5516,Z1973,Z1973⟩,⟨(R u124 Z2674 124),(R Z6604 u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3835,Z7691,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1451,Z4978,Z1451,Z1451⟩,⟨(R Z2186 u108 108),Z5688,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2952,Z6761,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3228,Z6951,(R u1 Z103 1)⟩,⟨Z1003,Z4170,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5126,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z6036,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u79 Z340 79),Z3508,(R Z7153 u108 108),(R u79 Z340 79)⟩,⟨(R u88 Z1177 88),Z4493,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1851,Z5385,Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R Z6400 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z537 u15 15),Z3688,(R Z7532 u108 108),(R Z537 u15 15)⟩,⟨Z1380,Z4707,Z1380,Z1380⟩,⟨(R u39 Z2003 39),Z5552,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2756 u56 56),(R (R Z6651 u108 108) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z3875,Z7725,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1477 29),Z5005,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2231,Z5723,Z2231,Z2231⟩,⟨(R u124 Z2987 124),Z6803,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3033 124),Z6839,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4068,Z7770,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5045,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2263 u60 60),Z5777,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z165,Z3319,Z6999,Z165⟩,⟨Z1031,Z4291,Z1031,Z1031⟩,⟨Z1756,Z5155,Z1756,Z1756⟩,⟨(R u16 Z2451 16),(R Z6100 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z447 65),Z3569,(R Z7265 u108 108),(R u65 Z447 65)⟩,⟨Z1254,Z4546,Z1254,Z1254⟩,⟨Z1930,Z5447,Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z569,Z3737,Z7580,Z569⟩,⟨Z1410,Z4939,Z1410,Z1410⟩,⟨(R u109 Z2116 109),Z5612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2803 39),Z6714,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6857,(R u1 Z37 1)⟩,⟨Z933,Z4103,(R Z7800 u108 108),Z933⟩,⟨(R u93 Z1535 93),Z5089,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),Z5852,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z218,Z3392,Z7025,Z218⟩,⟨Z1095,Z4363,Z1095,Z1095⟩,⟨Z1815,Z5192,Z1815,Z1815⟩,⟨(R u49 Z2502 49),Z6184,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z485,Z3613,Z7364,Z485⟩,⟨Z1323,Z4582,Z1323,Z1323⟩,⟨Z1960,Z5479,Z1960,Z1960⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6568 u128 128),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z585,Z3774,(R Z7611 u128 128),Z585⟩,⟨(R Z1438 u60 60),Z4961,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2159,Z5661,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6742,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3181,(R Z6880 u128 128),(R u65 Z69 65)⟩,⟨Z983,Z4145,Z7844,Z983⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5109,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2335 45),Z5992,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z283,Z3456,Z7098,Z283⟩,⟨Z1138,Z4442,Z1138,Z1138⟩,⟨Z1832,Z5364,Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z6260,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z507,Z3656,(R Z7500 u128 128),Z507⟩,⟨Z1353,Z4666,Z1353,Z1353⟩,⟨(R u39 Z1983 39),Z5530,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z714,Z3848,Z7699,Z714⟩,⟨(R u124 Z1455 124),Z4984,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2197,Z5700,Z2197,Z2197⟩,⟨(R Z2969 u60 60),Z6770,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3235,(R Z6958 u128 128),(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),Z4183,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z6047,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3527,(R Z7169 u128 128),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u88 Z1182 88),Z4514,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1860,Z5402,Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3712,Z7540,(R u79 Z543 79)⟩,⟨Z1384,Z4732,Z1384,Z1384⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5570,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2764 120),Z6664,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3879,Z7733,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1481 29),Z5011,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2236 u108 108),Z5736,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z6808,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3038,Z6843,(R u65 Z24 65)⟩,⟨Z905,Z4078,(R Z7776 u108 108),Z905⟩,⟨(R u29 Z1507 29),Z5056,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),Z5788,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3325,Z7003,Z181⟩,⟨Z1035,Z4296,Z1035,Z1035⟩,⟨Z1762,Z5160,Z1762,Z1762⟩,⟨Z2456,Z6128,Z2456,Z2456⟩⟩,⟨⟨Z466,Z3575,(R (R Z7277 u108 108) u128 128),Z466⟩,⟨(R u93 Z1286 93),Z4550,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1941,Z5455,Z1941,Z1941⟩,⟨(R u113 Z2612 113),Z6533,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z573,Z3756,Z7584,Z573⟩,⟨Z1414,Z4946,Z1414,Z1414⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u120 Z2817 120),Z6721,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3105,(R Z6862 u128 128),(R u1 Z41 1)⟩,⟨Z942,Z4116,Z7809,Z942⟩,⟨(R u29 Z1554 29),Z5093,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z5868,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3410,Z7042,(R u65 Z232 65)⟩,⟨(R Z1117 u24 24),Z4384,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1820,Z5320,Z1820,Z1820⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z491,Z3620,(R Z7378 u108 108),Z491⟩,⟨Z1330,Z4588,Z1330,Z1330⟩,⟨Z1965,Z5493,Z1965,Z1965⟩,⟨(R u124 Z2662 124),Z6580,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z605,Z3799,(R (R Z7617 u108 108) u128 128),Z605⟩,⟨Z1442,Z4967,Z1442,Z1442⟩,⟨Z2170,Z5666,Z2170,Z2170⟩,⟨Z2916,(R Z6747 u128 128),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3205 u128 128),Z6906,(R u1 Z89 1)⟩,⟨Z988,Z4150,Z988,Z988⟩,⟨(R u16 Z1616 16),Z5115,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u45 Z2339 45),(R Z6004 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3489,(R Z7121 u108 108),(R Z294 u72 72)⟩,⟨Z1160,Z4452,Z1160,Z1160⟩,⟨Z1836,Z5372,Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z6276,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z511,Z3675,Z7517,Z511⟩,⟨Z1357,Z4675,Z1357,Z1357⟩,⟨(R u39 Z1993 39),Z5535,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2720 113),(R Z6632 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z3855,Z7706,(R (R Z718 u77 77) u80 80)⟩,⟨Z1460,Z4991,Z1460,Z1460⟩,⟨Z2210,Z5710,Z2210,Z2210⟩,⟨(R u124 Z2975 124),Z6795,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3258 u128 128),(R Z6970 u128 128),(R u65 Z127 65)⟩,⟨Z1019,Z4256,Z1019,Z1019⟩,⟨Z1729,Z5137,Z1729,Z1729⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6059,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3533,Z7224,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1193,Z4519,Z1193,Z1193⟩,⟨Z1867,Z5411,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6432,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z547,Z3718,Z7544,Z547⟩,⟨Z1391,Z4908,Z1391,Z1391⟩,⟨(R u8 Z2043 8),Z5579,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2772 120),Z6680,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z793 16),Z3883,(R Z7741 u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1486 93),Z5016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),Z5742,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,Z6812,Z3012,Z3012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3023 u60 60),Z6829,(R u1 Z6 1)⟩,⟨(R u16 (R Z800 u15 15) 16),Z4050,(R Z7749 u108 108),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u93 Z1493 93),Z5024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z5756,Z2247,Z2247⟩⟩,⟨⟨(R u8 Z147 8),Z3267,(R Z6991 u128 128),(R u8 Z147 8)⟩,⟨Z1024,Z4274,Z1024,Z1024⟩,⟨Z1736,Z5143,Z1736,Z1736⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6072,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z406,Z3540,Z7249,Z406⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4530,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5432,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2579 49),(R Z6448 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3725,(R (R Z7551 u108 108) u128 128),(R u79 Z556 79)⟩,⟨Z1400,Z4914,Z1400,Z1400⟩,⟨(R u120 Z2073 120),Z5599,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2777,Z6692,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3051,(R Z6849 u108 108),(R u65 Z29 65)⟩,⟨Z924,Z4084,Z7782,Z924⟩,⟨(R u93 Z1528 93),Z5078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z5809,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3337,Z7014,(R Z189 u72 72)⟩,⟨(R u29 Z1057 29),Z4327,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1783 39),Z5176,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6148,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z476,Z3582,Z7324,Z476⟩,⟨Z1307,Z4563,Z1307,Z1307⟩,⟨Z1948,Z5463,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3762,Z7594,(R u16 Z578 16)⟩,⟨Z1421,Z4953,Z1421,Z1421⟩,⟨Z2150,Z5646,Z2150,Z2150⟩,⟨(R u120 Z2867 120),Z6726,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 (R u93 Z3147 93) 109),Z6869,(R u65 Z62 65)⟩,⟨Z962,Z4130,(R (R Z7822 u108 108) u128 128),Z962⟩,⟨(R u29 Z1568 29),Z5101,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5960,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z257,Z3422,(R Z7061 u108 108),Z257⟩,⟨(R u88 Z1124 88),Z4404,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1825,Z5343,Z1825,Z1825⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3639,Z7491,Z499⟩,⟨Z1341,Z4615,Z1341,Z1341⟩,⟨Z1970,Z5508,Z1970,Z1970⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6597 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3816,Z7688,(R (R Z616 u80 80) u108 108)⟩,⟨Z1447,Z4973,Z1447,Z1447⟩,⟨(R Z2183 u108 108),Z5675,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6757 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3211,Z6946,(R u1 Z100 1)⟩,⟨Z997,Z4162,Z997,Z997⟩,⟨(R (R Z1655 u80 80) u128 128),Z5121,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2360 109),Z6024,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,Z3503,Z7150,Z300⟩,⟨(R Z1172 u24 24),Z4475,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,Z5380,Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6349,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3683,Z7523,(R Z533 u15 15)⟩,⟨Z1368,Z4703,Z1368,Z1368⟩,⟨(R u39 Z2000 39),Z5545,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2752,(R Z6645 u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u79 Z767 79),Z3868,(R (R Z7717 u108 108) u128 128),(R u79 Z767 79)⟩,⟨(R u29 Z1473 29),Z5001,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z5718,Z2215,Z2215⟩,⟨(R u124 Z2984 124),Z6800,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3030 124),Z6833,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4063,(R Z7758 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5040,Z1500,Z1500⟩,⟨Z2255,Z5769,Z2255,Z2255⟩⟩,⟨⟨(R u8 Z159 8),(R (R Z3290 u56 56) u60 60),Z6995,(R u8 Z159 8)⟩,⟨(R u88 Z1028 88),Z4286,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1751,Z5150,Z1751,Z1751⟩,⟨Z2435,Z6088,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z440 65),Z3564,(R Z7258 u108 108),(R u65 Z440 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4534,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u109 Z1906 109),Z5442,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z6508 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3732,Z7559,(R u16 Z566 16)⟩,⟨Z1407,Z4920,Z1407,Z1407⟩,⟨(R u45 Z2095 45),Z5607,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,(R Z6705 u128 128),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3093 124),Z6853,(R u65 Z34 65)⟩,⟨Z930,Z4095,(R Z7795 u128 128),Z930⟩,⟨(R u93 Z1532 93),Z5086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2310 45),Z5841,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3357,(R Z7019 u108 108),(R Z193 u72 72)⟩,⟨(R u93 Z1082 93),Z4350,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5182,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),Z6164,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z481,Z3593,(R Z7355 u108 108),Z481⟩,⟨Z1317,Z4568,Z1317,Z1317⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨(R (R Z2650 u56 56) u60 60),Z6561,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z582 16),Z3767,(R Z7604 u128 128),(R u16 Z582 16)⟩,⟨Z1430,Z4957,Z1430,Z1430⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6738,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3169,Z6874,(R u65 Z66 65)⟩,⟨Z972,Z4138,Z7833,Z972⟩,⟨(R u93 Z1590 93),Z5105,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z5977,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z267,Z3452,(R Z7088 u108 108),Z267⟩,⟨(R u88 Z1134 88),Z4428,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1829,Z5354,Z1829,Z1829⟩,⟨(R u113 Z2517 113),Z6249,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z503,Z3647,Z7495,Z503⟩,⟨Z1348,Z4654,Z1348,Z1348⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6608,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3837,(R Z7696 u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1452 124),Z4980,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,Z5691,Z2187,Z2187⟩,⟨Z2963,(R Z6763 u128 128),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3229,(R Z6952 u108 108),(R u1 Z104 1)⟩,⟨Z1004,Z4171,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5127,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z6037,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u79 Z343 79),Z3509,(R (R Z7157 u108 108) u128 128),(R u79 Z343 79)⟩,⟨(R u88 Z1179 88),Z4494,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1854,Z5389,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6405,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3707,Z7533,(R u79 Z539 79)⟩,⟨Z1381,Z4708,Z1381,Z1381⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R Z2757 u56 56),(R (R Z6652 u108 108) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z3876,(R Z7726 u128 128),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1478 29),Z5006,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2232,Z5724,Z2232,Z2232⟩,⟨(R u124 Z2988 124),Z6804,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3034 124),Z6840,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4070,Z7771,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),Z5046,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2266 u60 60),Z5778,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z175,Z3320,(R Z7000 u128 128),Z175⟩,⟨(R u88 Z1032 88),Z4292,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1759,Z5156,Z1759,Z1759⟩,⟨(R u16 Z2453 16),Z6104,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z455 u77 77),Z3570,Z7266,(R Z455 u77 77)⟩,⟨(R u29 Z1255 29),Z4547,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z5449,Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3738,(R Z7581 u108 108),(R u16 Z570 16)⟩,⟨Z1411,Z4940,Z1411,Z1411⟩,⟨(R u109 Z2121 109),Z5618,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6717,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 (R Z3102 u108 108) 124),Z6858,(R u1 Z38 1)⟩,⟨Z934,Z4104,(R (R Z7802 u108 108) u128 128),Z934⟩,⟨(R u93 Z1536 93),Z5090,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z5855,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3395,Z7028,(R u65 Z221 65)⟩,⟨Z1102,Z4367,Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5316,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),Z6192,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z486,Z3614,(R Z7369 u128 128),Z486⟩,⟨Z1327,Z4583,Z1327,Z1327⟩,⟨Z1962,Z5480,Z1962,Z1962⟩,⟨(R (R Z2654 u56 56) u60 60),Z6572,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z593,Z3793,(R Z7612 u108 108),Z593⟩,⟨(R Z1439 u60 60),Z4964,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2160,Z5662,Z2160,Z2160⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6743,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3182,(R Z6882 u128 128),(R u65 Z70 65)⟩,⟨Z984,Z4146,Z7846,Z984⟩,⟨(R u93 Z1594 93),Z5110,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z5996,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z290,Z3458,Z7099,Z290⟩,⟨Z1140,Z4447,Z1140,Z1140⟩,⟨Z1833,Z5367,Z1833,Z1833⟩,⟨Z2522,Z6264,Z2522,Z2522⟩⟩,⟨⟨Z508,Z3671,Z7514,Z508⟩,⟨Z1354,Z4667,Z1354,Z1354⟩,⟨(R u39 Z1984 39),Z5531,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z715,Z3850,Z7702,Z715⟩,⟨(R u124 Z1457 124),Z4986,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨(R Z2970 u60 60),Z6774,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3237,Z6960,(R u65 Z118 65)⟩,⟨(R Z1011 u24 24),Z4186,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5132,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),Z6049,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3528,Z7207,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u88 Z1184 88),Z4515,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1863,Z5403,Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6420,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3713,Z7541,(R u79 Z544 79)⟩,⟨Z1385,Z4905,Z1385,Z1385⟩,⟨(R u39 Z2035 39),Z5571,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z789 16),Z3880,(R Z7734 u108 108),(R u16 Z789 16)⟩,⟨(R u29 Z1483 29),Z5012,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2237 u108 108),Z5737,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z6809,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3041,Z6844,(R u65 Z25 65)⟩,⟨Z906,Z4079,(R Z7777 u108 108),Z906⟩,⟨(R u29 Z1508 29),Z5073,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z5797,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3326,(R Z7008 u128 128),Z182⟩,⟨Z1039,Z4306,Z1039,Z1039⟩,⟨Z1763,Z5163,Z1763,Z1763⟩,⟨(R (R Z2482 u108 108) u128 128),Z6132,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z469,Z3577,Z7278,Z469⟩,⟨(R u93 Z1287 93),Z4551,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z574,Z3758,Z7585,Z574⟩,⟨Z1415,Z4947,Z1415,Z1415⟩,⟨Z2140,Z5636,Z2140,Z2140⟩,⟨(R u120 Z2818 120),Z6722,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 (R u29 Z3115 29) 45),(R Z6863 u108 108),(R u1 Z42 1)⟩,⟨Z943,Z4118,Z7810,Z943⟩,⟨(R u29 Z1555 29),Z5095,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z5874,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3412,Z7045,(R u65 Z233 65)⟩,⟨(R Z1118 u24 24),Z4395,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1821,Z5322,Z1821,Z1821⟩,⟨(R u113 Z2509 113),(R Z6208 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z492,Z3632,(R (R Z7382 u108 108) u128 128),Z492⟩,⟨Z1332,Z4595,Z1332,Z1332⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨(R u124 Z2663 124),Z6584,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z612 u80 80),Z3800,Z7618,(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),Z4968,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2171,Z5667,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6753,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3206 u128 128),Z6908,(R u1 Z90 1)⟩,⟨Z989,Z4151,Z989,Z989⟩,⟨(R u16 Z1625 16),Z5116,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2356 109),Z6008,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3493,Z7122,(R Z295 u72 72)⟩,⟨Z1167,Z4467,Z1167,Z1167⟩,⟨Z1837,Z5373,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6280,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z512,Z3677,Z7519,Z512⟩,⟨Z1358,Z4676,Z1358,Z1358⟩,⟨(R u39 Z1994 39),Z5536,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2731,(R Z6636 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z3856,Z7707,(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1469 29),Z4992,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2211,Z5711,Z2211,Z2211⟩,⟨(R u124 Z2976 124),Z6796,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3259 u128 128),Z6982,(R u65 Z128 65)⟩,⟨(R u88 Z1020 88),Z4262,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1730,Z5138,Z1730,Z1730⟩,⟨(R u45 Z2394 45),Z6060,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3534,Z7240,(R u8 Z366 8)⟩,⟨Z1200,Z4520,Z1200,Z1200⟩,⟨(R Z1868 u108 108),Z5417,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2575,Z6436,Z2575,Z2575⟩⟩,⟨⟨Z548,Z3719,(R Z7545 u128 128),Z548⟩,⟨Z1392,Z4909,Z1392,Z1392⟩,⟨(R u8 Z2045 8),Z5580,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2773 120),Z6681,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3884,Z7742,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1488 93),Z5019,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z5745,Z2241,Z2241⟩,⟨Z3017,Z6813,Z3017,Z3017⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3026 124),Z6830,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4051,(R Z7750 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5027,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2249,Z5759,Z2249,Z2249⟩⟩,⟨⟨(R u8 Z153 8),Z3268,Z6992,(R u8 Z153 8)⟩,⟨Z1025,Z4276,Z1025,Z1025⟩,⟨Z1737,Z5146,Z1737,Z1737⟩,⟨(R u109 Z2420 109),(R Z6076 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3542,(R Z7250 u108 108),(R u1 Z408 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4531,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u45 Z1880 45),Z5434,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),Z6496,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3726,Z7552,(R u79 Z557 79)⟩,⟨Z1402,Z4915,Z1402,Z1402⟩,⟨(R (R Z2078 u72 72) u103 103),Z5602,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3080 124),Z6850,(R u65 Z30 65)⟩,⟨Z925,Z4086,Z7784,Z925⟩,⟨(R u93 Z1529 93),Z5079,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z5810,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3339,(R Z7015 u128 128),(R Z190 u72 72)⟩,⟨(R u93 Z1070 93),Z4332,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5177,Z1789,Z1789⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6152,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z477,Z3585,Z7345,Z477⟩,⟨Z1309,Z4564,Z1309,Z1309⟩,⟨Z1949,Z5464,Z1949,Z1949⟩,⟨Z2626,Z6552,Z2626,Z2626⟩⟩,⟨⟨Z579,Z3763,Z7597,Z579⟩,⟨Z1424,Z4954,Z1424,Z1424⟩,⟨Z2151,Z5652,Z2151,Z2151⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6729,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3150 93) 109),Z6870,(R u65 Z63 65)⟩,⟨Z967,Z4131,(R Z7825 u108 108),Z967⟩,⟨(R u93 Z1580 93),Z5102,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z5964,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z261 8),Z3427,Z7082,(R u8 Z261 8)⟩,⟨Z1131,Z4422,Z1131,Z1131⟩,⟨Z1826,Z5345,Z1826,Z1826⟩,⟨(R u113 Z2514 113),Z6228,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z500,Z3641,Z7492,Z500⟩,⟨Z1344,Z4619,Z1344,Z1344⟩,⟨Z1971,Z5510,Z1971,Z1971⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6600 u128 128),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3823,Z7689,(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1448 124),Z4974,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2184 u108 108),Z5678,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z6758,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3216,Z6948,(R u1 Z101 1)⟩,⟨Z998,Z4163,Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5122,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6028 u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3505,(R Z7151 u128 128),(R u8 Z303 8)⟩,⟨(R Z1173 u24 24),Z4479,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1848,Z5381,Z1848,Z1848⟩,⟨(R u49 Z2531 49),Z6372,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3684,Z7528,(R Z534 u15 15)⟩,⟨Z1369,Z4704,Z1369,Z1369⟩,⟨(R u39 Z2001 39),Z5546,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2754,(R Z6648 u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z768 79),Z3873,Z7718,(R u79 Z768 79)⟩,⟨(R u29 Z1474 29),Z5002,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2229,Z5719,Z2229,Z2229⟩,⟨(R u124 Z2985 124),Z6801,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3031 124),Z6834,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4064,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5041,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2257,Z5772,Z2257,Z2257⟩⟩,⟨⟨(R u8 Z160 8),Z3317,Z6996,(R u8 Z160 8)⟩,⟨Z1029,Z4288,Z1029,Z1029⟩,⟨Z1753,Z5151,Z1753,Z1753⟩,⟨(R u16 Z2442 16),Z6092,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u65 Z441 65),Z3566,Z7259,(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4535,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z1920 u103 103),Z5443,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6512,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z567,Z3733,Z7578,Z567⟩,⟨Z1408,Z4937,Z1408,Z1408⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2801 39),(R Z6708 u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨Z35,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6855 u128 128),Z35⟩,⟨Z931,Z4099,(R Z7797 u108 108),Z931⟩,⟨(R u93 Z1533 93),Z5087,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),Z5845,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z194,Z3359,(R Z7020 u108 108),Z194⟩,⟨(R u93 Z1083 93),Z4351,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5185,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),(R Z6168 u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z482,Z3594,Z7362,Z482⟩,⟨Z1321,Z4571,Z1321,Z1321⟩,⟨Z1956,Z5475,Z1956,Z1956⟩,⟨(R Z2651 u56 56),Z6564,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z583 16),Z3769,(R Z7605 u108 108),(R u16 Z583 16)⟩,⟨(R Z1436 u60 60),Z4959,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2157,Z5657,Z2157,Z2157⟩,⟨(R u120 Z2878 120),Z6739,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3176,Z6875,(R u65 Z67 65)⟩,⟨Z979,Z4142,Z7834,Z979⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5106,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2333 45),Z5980,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3454,Z7089,Z281⟩,⟨(R u88 Z1135 88),Z4430,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1830,Z5357,Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z6252,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z504,Z3649,Z7496,Z504⟩,⟨Z1349,Z4655,Z1349,Z1349⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z6612,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z682 16),Z3843,Z7697,(R u16 Z682 16)⟩,⟨Z1453,Z4981,Z1453,Z1453⟩,⟨(R Z2188 u108 108),Z5693,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2964,Z6765,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3232,Z6955,(R u65 Z115 65)⟩,⟨Z1005,Z4172,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6040,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3510,Z7158,(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1180 88),Z4495,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1856,Z5397,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z541,Z3708,(R Z7538 u128 128),Z541⟩,⟨Z1382,Z4730,Z1382,Z1382⟩,⟨(R u39 Z2031 39),Z5557,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2762 120),Z6656,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z3877,(R Z7729 u128 128),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1479 29),Z5007,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2233,Z5732,Z2233,Z2233⟩,⟨Z2989,(R Z6805 u128 128),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3035 124),(R Z6841 u108 108),(R u65 Z22 65)⟩,⟨Z894,Z4071,Z7773,Z894⟩,⟨(R u29 Z1505 29),Z5049,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2267 u60 60),Z5781,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z176,Z3323,Z7001,Z176⟩,⟨(R u88 Z1033 88),Z4294,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1760,Z5158,Z1760,Z1760⟩,⟨(R u16 Z2454 16),Z6108,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z459,Z3572,(R Z7272 u108 108),Z459⟩,⟨(R u29 Z1261 29),Z4548,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1937,Z5452,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6528,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3739,Z7582,(R u16 Z571 16)⟩,⟨Z1412,Z4941,Z1412,Z1412⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2807 39),Z6718,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6860,(R u1 Z39 1)⟩,⟨Z936,Z4114,Z7803,Z936⟩,⟨Z1552,Z5091,Z1552,Z1552⟩,⟨(R u109 Z2316 109),Z5856,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3397,Z7029,(R u65 Z226 65)⟩,⟨Z1114,Z4378,Z1114,Z1114⟩,⟨Z1818,Z5317,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z488,Z3615,Z7371,Z488⟩,⟨Z1328,Z4584,Z1328,Z1328⟩,⟨Z1963,Z5489,Z1963,Z1963⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6573 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z594,Z3794,(R Z7613 u108 108),Z594⟩,⟨Z1440,Z4965,Z1440,Z1440⟩,⟨Z2161,Z5663,Z2161,Z2161⟩,⟨(R (R u120 Z2887 120) u128 128),Z6745,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3183,Z6896,(R u65 Z71 65)⟩,⟨Z985,Z4147,Z985,Z985⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5113,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2337 45),Z6000,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z291,Z3475,Z7101,Z291⟩,⟨Z1146,Z4450,Z1146,Z1146⟩,⟨Z1834,Z5368,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R Z6268 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z509,Z3672,(R Z7515 u108 108),Z509⟩,⟨Z1355,Z4671,Z1355,Z1355⟩,⟨(R u39 Z1987 39),Z5532,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2714 113),(R Z6625 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z716,Z3852,(R Z7704 u128 128),Z716⟩,⟨(R u124 Z1458 124),Z4989,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2199,Z5707,Z2199,Z2199⟩,⟨(R Z2972 u60 60),(R Z6778 u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3254,Z6963,(R u65 Z125 65)⟩,⟨(R u88 Z1016 88),Z4187,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1712,Z5133,Z1712,Z1712⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6052,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3530,Z7212,(R u8 Z360 8)⟩,⟨Z1186,Z4516,Z1186,Z1186⟩,⟨(R Z1865 u108 108),Z5407,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2556 113),(R Z6424 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3715,Z7542,(R u79 Z545 79)⟩,⟨Z1388,Z4906,Z1388,Z1388⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5572,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2769,(R Z6672 u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z3881,Z7735,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1484 93),Z5014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),Z5738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z6810,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3042,Z6845,(R u65 Z26 65)⟩,⟨Z907,Z4080,(R Z7778 u108 108),Z907⟩,⟨(R u29 Z1509 29),Z5074,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),Z5800,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z183,Z3327,(R Z7009 u108 108),Z183⟩,⟨Z1042,Z4308,Z1042,Z1042⟩,⟨Z1765,Z5164,Z1765,Z1765⟩,⟨(R (R Z2483 u80 80) u108 108),Z6136,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z471,Z3578,Z7285,Z471⟩,⟨(R u93 Z1292 93),Z4552,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z575,Z3759,Z7586,Z575⟩,⟨Z1416,Z4950,Z1416,Z1416⟩,⟨Z2145,Z5638,Z2145,Z2145⟩,⟨(R u120 Z2820 120),Z6723,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 (R u29 Z3121 29) 45),(R Z6864 u108 108),(R u1 Z43 1)⟩,⟨Z958,Z4119,(R Z7816 u128 128),Z958⟩,⟨(R u29 Z1557 29),Z5096,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z5890,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3413,(R Z7046 u108 108),(R Z244 u77 77)⟩,⟨(R Z1119 u24 24),Z4399,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1822,Z5331,Z1822,Z1822⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z496,Z3633,Z7383,Z496⟩,⟨Z1333,Z4599,Z1333,Z1333⟩,⟨Z1967,Z5497,Z1967,Z1967⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6588,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3811,Z7620,(R (R Z613 u80 80) u108 108)⟩,⟨Z1444,Z4969,Z1444,Z1444⟩,⟨Z2179,Z5670,Z2179,Z2179⟩,⟨(R u113 Z2927 113),Z6754,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3207 u128 128),Z6909,(R u1 Z91 1)⟩,⟨Z991,Z4152,Z991,Z991⟩,⟨(R Z1628 u24 24),Z5117,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2357 109),Z6012,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3495,(R Z7127 u128 128),(R Z296 u72 72)⟩,⟨(R Z1169 u24 24),Z4470,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1838,Z5375,Z1838,Z1838⟩,⟨(R u49 Z2527 49),Z6284,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z522,Z3679,Z7520,Z522⟩,⟨Z1359,Z4687,Z1359,Z1359⟩,⟨(R u39 Z1996 39),Z5537,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2734,(R Z6640 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z3857,Z7708,(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1470 29),Z4996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨Z2978,Z6797,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3260 u128 128),Z6984,(R u65 Z129 65)⟩,⟨(R u88 Z1021 88),Z4266,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1733,Z5139,Z1733,Z1733⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6064,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3536,(R Z7241 u108 108),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u88 Z1229 88),Z4526,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1869 u108 108),Z5420,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3721,(R Z7546 u108 108),(R u79 Z550 79)⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨(R u8 Z2048 8),Z5586,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2774 120),Z6683,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3885,Z7743,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1489 93),Z5020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z5746,Z2243,Z2243⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40778 ok40778)
