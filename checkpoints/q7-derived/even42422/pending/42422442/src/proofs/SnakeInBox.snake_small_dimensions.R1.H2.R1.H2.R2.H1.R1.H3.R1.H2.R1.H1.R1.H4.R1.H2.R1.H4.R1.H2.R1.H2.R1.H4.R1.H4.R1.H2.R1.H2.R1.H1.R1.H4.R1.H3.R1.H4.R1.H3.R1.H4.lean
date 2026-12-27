import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s27216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 7046897713) (lf 9371810759746200797200) (lf 7046897713) (lf 7046897713)) (node (lf 128107668906183) (lf 1130517865612050452) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 936838891037130788) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 774698305241579536) (lf 9731907717) (lf 9731907717)) (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 1130534361507938372) (lf 5436416017) (lf 5436416017)) (node (lf 15973843152) (lf 7674728341350577111096) (lf 15973843152) (lf 15973843152))) (node (node (lf 114908697059465) (lf 1008905279020490804) (lf 114908697059465) (lf 114908697059465)) (node (lf 516139) (lf 9298113875234985246772) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 747672313524437000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658288700)) (node (node (lf 118759605059732) (lf 1008922877850550356) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953567416) (lf 7896161338824648720460) (lf 12953567416) (lf 12953567416)) (node (lf 1826911) (lf 78073915899918) (lf 1826911) (lf 1826911)) (lf 3359023))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 9298167898639304491024) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443753096) (lf 137999849750566) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 7969822193439333613606) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 963849490866397200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 8264961095818015064110) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 138001997889606) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 9076861034940148318264) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801122309) (lf 1135007172595253302) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056363) (lf 8265042165009354391606) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 7674728314962298044424) (lf 14564384969) (lf 14564384969)) (lf 115457101795695841518534718)) (node (node (lf 122058542596238) (lf 1144037459110920259) (lf 122058542596238) (lf 122058542596238)) (node (lf 97926681115941660810297348) (lf 9372081014206750490710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838173) (lf 891794098670321684) (lf 8657838173) (lf 8657838173)) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 138001997414448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1044926381605847078) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 954857684640227372) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 9298077843139431333934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 1130533264412213352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 1062957272789778500) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295408773) (lf 1008911876090257472) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 7527172407557188288576) (lf 1548461) (lf 1548461)) (node (lf 680011) (lf 7969930263337716285448) (lf 680011) (lf 680011)) (lf 3350935)) (node (node (lf 1026919682631049378) (lf 9371720687753653223440) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575462789314) (lf 1098953083653939208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 7969741127546529169444) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 9371810775139363586092) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 1130512370469748792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 972886377069330480) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 954870335063883822) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 7379562419573154644020) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 6789140484234552836104) (lf 65426781003847) (lf 65426781003847)) (node (lf 135256306680024) (lf 9076861048134287851600) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14429642899) (lf 1144024264971190339) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 9298122889031309770816) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 7674584201973245181964) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 3825524773) (lf 9297969740255699828752) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 137998239137806) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 7969822192339821985828) (lf 7852630117) (lf 7852630117)) (lf 3359055)))) (node (node (node (node (lf 548871) (lf 3227993) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 7822338300747308433424) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1130494776001740822) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 9003056033251550101540) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 878300893047848976) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 7084360467899201519662) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 107760730013723) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 882806690624864312) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 1144013269854871604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 352283) (lf 9371909858729212428340) (lf 352283) (lf 352283)) (node (lf 53332287348821) (lf 936823494652854280) (lf 53332287348821) (lf 53332287348821)) (lf 1139548161054703804)) (node (node (lf 221195) (lf 1144030866671910996) (lf 221195) (lf 221195)) (node (lf 581699) (lf 8265105227498765598796) (lf 581699) (lf 581699)) (node (lf 778327) (lf 9076861011850404134926) (lf 778327) (lf 778327)) (lf 3506479))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 6715398563727063498796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 1130512369261789222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 7969876236634862157862) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 7527136368864564609070) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130533262801600592) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 7674737355146901635140) (lf 16443416757) (lf 16443416757))) (node (node (lf 1243039680132456452) (lf 900825489529700416) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4362575917) (lf 9298077847537477845046) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 8781532959386884407304) (lf 15101272277) (lf 15101272277)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 1144052852273938499) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194929471084095537232) (lf 7674584207470803320854) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 7527091331768779194412) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 129749620228123) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484331) (lf 882806686598234160) (lf 16980484331) (lf 16980484331))) (node (node (lf 96216999387275) (lf 1008900885470511148) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107859607) (lf 9298113871936450363438) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 138004279591016) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 8560226107782356140102) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252047976952643590) (lf 1135014321366990912) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362592311) (lf 9298059838636526469184) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 8707836055084459556872) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 1368103) (lf 7527055287578597376016) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1130481581190922252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 828752495148138532) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 9298059827641410191404) (lf 3288719405) (lf 3288719405)) (node (lf 7449698375) (lf 1130533261190987832) (lf 7449698375) (lf 7449698375)) (node (lf 17114718443) (lf 114357799878704) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 1008901980485607470) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 8265006135112823734324) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 9076861061328427384936) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10134659209) (lf 963882476215304259) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 9372081002112122585152) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 8560181039900245147660) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 3288653833) (lf 7527091316375616405520) (lf 3288653833) (lf 3288653833)) (node (lf 48933166948361) (lf 1130517865209397262) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 7674728330355460833316) (lf 6778560549) (lf 6778560549)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 9371864802941729341456) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130511268676403222) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 828753594659766310) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8264952088618760306734) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 1130522267014070342) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 9002902921859335503928) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 900827140072210486) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 7379562420672666271798) (lf 1548467) (lf 1548467)) (node (lf 1549291054346977364) (lf 74775381016584) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2089087)) (node (node (lf 14765490324) (lf 1135024762163740739) (lf 14765490324) (lf 14765490324)) (node (lf 1630403) (lf 9372081008709192351820) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 747678905225494548) (lf 17114603743) (lf 17114603743)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 7895990184446622285868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 1130533259983028262) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908937) (lf 891803994274971686) (lf 1908937) (lf 1908937))) (node (node (lf 95117487743109) (lf 783720904101576748) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 9298023799943902789678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 1130538760359821392) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 891820486949388356) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925139) (lf 918841539252813888) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 9298113876334496874550) (lf 8389107757) (lf 8389107757)) (node (lf 15101272265) (lf 7674737322161552801800) (lf 15101272265) (lf 15101272265)) (lf 70926889394241)) (node (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1130504670667014152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709823844560) (lf 9002893895968383074326) (lf 123709823844560) (lf 123709823844560)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3162487) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 9297978762848117375020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 134148203610139) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 1098979471933243440) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 1135014320024813612) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 9298167915131978907694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 129750962896923) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 1044943973791891526) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159251) (lf 1144021520621748288) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 8265060184905422045248) (lf 8523341879) (lf 8523341879)) (node (lf 1827027) (lf 972852294893371400) (lf 1827027) (lf 1827027)) (lf 3178765)) (node (node (lf 100617059360903) (lf 9297942718657935556624) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 1130512367516958732) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 972867685371478052) (lf 1925283) (lf 1925283)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 9371864818334892130348) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879407054862) (lf 891820486613844036) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718383) (lf 118755846455344) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509398541) (lf 819754099167117364) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526453) (lf 8265042163909842763828) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 747672308155727880) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1108015259296120940) (lf 2072827) (lf 2072827))) (node (node (lf 14563860617) (lf 1008918479804039244) (lf 14563860617) (lf 14563860617)) (node (lf 70922862534705) (lf 9371864833728054919240) (lf 70922862534705) (lf 70922862534705)) (node (lf 16980386013) (lf 9076842996352382992396) (lf 16980386013) (lf 16980386013)) (lf 3260711)) (node (node (lf 7046750217) (lf 9297978747454954586128) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 1130534357884059662) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 7969885242734605287460) (lf 15906676933) (lf 15906676933)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 9371900831738748370960) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1130537656955863062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1098969576328527910) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 7379517380278345973806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 1098987168514752539) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549875) (lf 8560262128882793775160) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 954870335600754742) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 14564384981) (lf 8560117987306438590472) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634747998)) (node (node (lf 12751913102) (lf 1135030262339436640) (lf 12751913102) (lf 12751913102)) (node (lf 46734412161093) (lf 9371954912317672259668) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 7969822183543728963604) (lf 2089183) (lf 2089183)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 7379508371979579588652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 138001057775664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 8781623047872106397734) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988677) (lf 864785690951942188) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 9298059828740921819182) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 1098997064119549979) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 8560262135479863541828) (lf 17114783987) (lf 17114783987))) (node (node (lf 1745045) (lf 963875884313002048) (lf 1745045) (lf 1745045)) (node (lf 16980123837) (lf 9371909859828724056118) (lf 16980123837) (lf 16980123837)) (node (lf 761939) (lf 8781541966586139164680) (lf 761939) (lf 761939)) (lf 3227907)) (node (node (lf 1351717) (lf 7822194185559232315408) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1130522262853320712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942187) (lf 747687701318516772) (lf 942187) (lf 942187)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3309943) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 7822284272944942678060) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 8590327835) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484269) (lf 972885277557686320) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 7527091336166825705524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 1098987169320435782) (lf 16443580633) (lf 16443580633))) (node (node (lf 1761431) (lf 963880284506996808) (lf 1761431) (lf 1761431)) (node (lf 1581247) (lf 8265096213702441074752) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 1062924287440945160) (lf 2056403) (lf 2056403)) (lf 3162383)) (node (node (lf 1035923583015338118) (lf 7527082309176361648144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 1098968476816900132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973))) (node (node (node (lf 9740205138888510980100) (lf 3473791) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 9371900847131911159852) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448841) (lf 1130522266879852612) (lf 5436448841) (lf 5436448841)) (node (lf 16040927441) (lf 130850474541104) (lf 16040927441) (lf 16040927441))) (node (node (lf 5436219409) (lf 900827139937992756) (lf 5436219409) (lf 5436219409)) (node (lf 499755) (lf 8265060178308352278580) (lf 499755) (lf 499755)) (node (lf 135804653068439) (lf 7674593206973476683784) (lf 135804653068439) (lf 135804653068439)) (lf 2072701)) (node (node (lf 14564139157) (lf 1144026468625399884) (lf 14564139157) (lf 14564139157)) (node (lf 106115624304824) (lf 9298122893429356281928) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810645) (lf 7969732108252646506510) (lf 1810645) (lf 1810645)) (lf 3440941)) (node (node (lf 3825508361) (lf 7822284257551779889168) (lf 3825508361) (lf 3825508361)) (node (lf 110514274869385) (lf 137998641790996) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 8560226089090658467876) (lf 15369543845) (lf 15369543845)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 7046832137) (lf 7527172381168909221904) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125705) (lf 1130522263658627092) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 8560262117887677497380) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 783715955024183312) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 1098986069003108379) (lf 6510223377) (lf 6510223377)) (node (lf 15973810384) (lf 7969876246530466807864) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697043081) (lf 1008913530995081268) (lf 114908697043081) (lf 114908697043081)) (node (lf 516123) (lf 9371900851529957670964) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 828737101985349640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852675792889672121417788)) (node (node (lf 972878684649324680) (lf 1135023662652096579) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953551032) (lf 8265096220299510841420) (lf 12953551032) (lf 12953551032)) (node (lf 6510338135) (lf 828740405352136718) (lf 6510338135) (lf 6510338135)) (lf 3408175))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 9371954874934276915216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 1130504672680280102) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 963877532305375248) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103916265447589) (lf 9297978763947629002798) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 972891874627551259) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 1062950675720011832) (lf 16980549813) (lf 16980549813))) (node (node (lf 1243039678052057092) (lf 1135007169977540662) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1126004373065187498) (lf 9371846809433940754486) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564384969) (lf 7969876220142187741192) (lf 14564384969) (lf 14564384969)) (lf 1148555360443678942)) (node (node (lf 6510092305) (lf 1144037463741677664) (lf 6510092305) (lf 6510092305)) (node (lf 97926681115943859833552900) (lf 9372081019704308629600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510288977) (lf 8560262109091584475156) (lf 6510288977) (lf 6510288977)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 9297969755648862617644) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 138002668585008) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 9076861025044543668262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 954870334929666092) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 9371864819434403758126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 9076897070334237114436) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295670933) (lf 1008913531800387648) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 7822320312737077985344) (lf 16980091053) (lf 16980091053)) (node (lf 679963) (lf 8560226073697495678984) (lf 679963) (lf 679963)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 6641611572038928285712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963880284776317062) (lf 1130537656016338952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 7527172396562072010796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747527) (lf 1130517868027969592) (lf 7449747527) (lf 7449747527)) (node (lf 8523735147) (lf 1044943972181000240) (lf 8523735147) (lf 8523735147))) (node (node (lf 5435957263) (lf 963865983540813870) (lf 5435957263) (lf 5435957263)) (node (lf 4362543157) (lf 7527136372163099492404) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 7231862342004387381256) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 8707908156658962727000) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12282159239) (lf 1144024269602144328) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 9371909865326282195008) (lf 1564847) (lf 1564847)) (node (lf 6510321741) (lf 9076545758776975998988) (lf 6510321741) (lf 6510321741)) (lf 3326229)) (node (node (lf 2617548809) (lf 9371756716550672252944) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 1130504671069667342) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 7896125277042280857616) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 137998776008726) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 1044925282094219300) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 878301992559493136) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7527082325669036064814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 138001863671876) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577896691) (lf 7674737348549831868472) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941237388) (lf 1144021519816441908) (lf 114358941237388) (lf 114358941237388)) (node (lf 1007659) (lf 9298167918430513791028) (lf 1007659) (lf 1007659)) (node (lf 48934106603593) (lf 972852292208689160) (lf 48934106603593) (lf 48934106603593)) (lf 1139548161054572732)) (node (node (lf 14832279693) (lf 1008923975214694486) (lf 14832279693) (lf 14832279693)) (node (lf 614467) (lf 9298122895628379537484) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 1071934785230585870) (lf 8523604055) (lf 8523604055)) (lf 3522863))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 7084333445201925619756) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 882796795020214310) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988683) (lf 1135014318145765392) (lf 11610988683) (lf 11610988683)) (node (lf 134702322458773) (lf 7822284274044454305838) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 1130534362313244752) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 7969885260326791331908) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220755) (lf 900825483422752832) (lf 1220755) (lf 1220755)) (node (lf 8389140541) (lf 9371864823832450269238) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 9002893888271801679880) (lf 14564368585) (lf 14564368585)) (lf 70927023841377)) (node (node (lf 319523) (lf 1144052856904466556) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 1130485978969063432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095064) (lf 747680004737122326) (lf 123709958095064) (lf 123709958095064)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 7822239236948668891180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 138004547862576) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 891813885987192880) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956871) (lf 1008900880973979692) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 9371900848231422787630) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1130534364192292972) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 936857582734803014) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044238822162438) (lf 1144019866924613667) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9371846814931498893376) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 8781623031379431981064) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 3691372583) (lf 7822203192758487072784) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 1130484879725854732) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 882795691481890852) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449665551) (lf 1130537659237564472) (lf 7449665551) (lf 7449665551)) (node (lf 16040943791) (lf 1044953867785797680) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 1135002771931029550) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526455) (lf 9298023803242437673012) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215052822) (lf 8560027915313891016712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 9076870070726705397868) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 963882483530252364) (lf 12416376981) (lf 12416376981)) (node (lf 8657575999) (lf 7896125307828606435400) (lf 8657575999) (lf 8657575999)) (node (lf 8389369933) (lf 891789700623810572) (lf 8389369933) (lf 8389369933)) (lf 3178785)) (node (node (lf 7046832167) (lf 7822239221555506102288) (lf 7046832167) (lf 7046832167)) (node (lf 57729259970569) (lf 972855590743400462) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7969876235535350530084) (lf 15638241477) (lf 15638241477)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 7896161305839299887120) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 1130517865746268182) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 936839987327270950) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 900799095143686160) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9297969756748374245422) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 1130531063107223622) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 891813889879621688) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 918834384642531382) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 7527136373262611120182) (lf 1548459) (lf 1548459)) (node (lf 1549287205854937160) (lf 7231952413996934955016) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 70927023792239)) (node (node (lf 14765490316) (lf 1135024766928781398) (lf 14765490316) (lf 14765490316)) (node (lf 1663171) (lf 8265105231896812109908) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 828743699055116308) (lf 1843423) (lf 1843423)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 8264925065921484406828) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59929625468997) (lf 1130534359494672422) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 7969930279830390702118) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021453) (lf 783720897659125804) (lf 11611021453) (lf 11611021453)) (node (lf 9002839869819446395028) (lf 9371810776238875213870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 138002668978256) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390102) (lf 7969930296323065118788) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14295408787) (lf 954868685058244672) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 9371900852629469298742) (lf 12953559221) (lf 12953559221)) (node (lf 1843417) (lf 7969885227341442498568) (lf 1843417) (lf 1843417)) (lf 3187075)) (node (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1130511267736879112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942181) (lf 8560181045397803286550) (lf 942181) (lf 942181)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3211639) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 9371765739143089799212) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 138005084799024) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 101163660148784) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 9371954891426951331886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 134149009473563) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798361) (lf 9076861042636729712710) (lf 16577798361) (lf 16577798361))) (node (node (lf 14429642899) (lf 918844288233209928) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 9298077853035035983936) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 9003056017858387312648) (lf 1827019) (lf 1827019)) (lf 3195149)) (node (node (lf 127005875364007) (lf 9371729694952907980816) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1130517865075179532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1044925280483147812) (lf 1990851) (lf 1990851)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 7896161321232462676012) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879407022094) (lf 1130512371275055172) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 1099005860212703280) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3288473609) (lf 864790095440904244) (lf 3288473609) (lf 3288473609)) (node (lf 12953526453) (lf 9371846808334429126708) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 6789149491433807593480) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 14564139159) (lf 1135019264605519939) (lf 14564139159) (lf 14564139159)) (node (lf 8657575993) (lf 8265096218100487585864) (lf 8657575993) (lf 8657575993)) (node (lf 1843421) (lf 9076861010750892507148) (lf 1843421) (lf 1843421)) (lf 3326247)) (node (node (lf 3825606693) (lf 9371765723749927010320) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745161) (lf 1130538755930636302) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 8560181053094384680996) (lf 15906676901) (lf 15906676901)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 8265105194513416765456) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 1130538756467507222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1107976775717486630) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 954842291477438480) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 7527091332868290822190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1130537660177088582) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 8781623057767711047736) (lf 16443662549) (lf 16443662549))) (node (node (lf 945853788350218387) (lf 1008906383028650038) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056383) (lf 9298023804341949300790) (lf 2056383) (lf 2056383)) (node (lf 14564384981) (lf 9002839845076273135624) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634747966)) (node (node (lf 14899396750) (lf 1135030259721961539) (lf 14899396750) (lf 14899396750)) (node (lf 97926681115943860034904130) (lf 9372081013107238862932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 8560117993903508357140) (lf 1843297) (lf 1843297)) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 7527082324569524437036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 107756703318043) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 9002983976757023670310) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 878307491996762156) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508519) (lf 7822338317239982850094) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1130537661385048152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 972885280242204740) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925125) (lf 963875879145463872) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 9298167919530025418806) (lf 12685058221) (lf 12685058221)) (node (lf 761931) (lf 9002902895471056437256) (lf 761931) (lf 761931)) (lf 3260675)) (node (node (lf 3557138469) (lf 7895981161854204739600) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 1130531058946473992) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 6789149506826970382372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 3342711) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 7896071249239915102252) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 16845373488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1044942872669356080) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854093) (lf 878307492130979886) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 7969669054559328321544) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 8560262142076933308496) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642887) (lf 1008916274136809539) (lf 14429642887) (lf 14429642887)) (node (lf 17114341567) (lf 9298113881832055013440) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 1071931486695702536) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 1035927981061849222) (lf 7822230214356251344912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 1098955282677194764) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1107975676205858852) (lf 7315726437) (lf 7315726437)) (lf 3457357))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (node (lf 4362477585) (lf 8265105209906579554348) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 1044942872669356059) (lf 6510223437) (lf 6510223437)) (node (lf 15906709713) (lf 134149009473584) (lf 15906709713) (lf 15906709713))) (node (node (lf 82209907429028706310520840) (lf 918833285130903604) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 499739) (lf 9298077846437966217268) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (lf 70926889558125)) (node (node (lf 14564139145) (lf 963886874261880899) (lf 14564139145) (lf 14564139145)) (node (lf 106115624304824) (lf 9298167929425630068808) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353229) (lf 7969741115451901263886) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 7046897701) (lf 7896071233846752313360) (lf 7046897701) (lf 7046897701)) (node (lf 119311039013063) (lf 1130504671472320532) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 8781587017975575740452) (lf 1892455) (lf 1892455)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 7046897673) (lf 7896107262643771342864) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147913) (lf 1130531059751780372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 8781623046772594769956) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490069641) (lf 783705504496336912) (lf 13490069641) (lf 13490069641)) (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 1130537660042870852) (lf 53331750395977) (lf 53331750395977)) (node (lf 15839592656) (lf 8707746009480191049784) (lf 15839592656) (lf 15839592656))) (node (node (lf 79724123619464) (lf 1135006073083625524) (lf 79724123619464) (lf 79724123619464)) (node (lf 417835) (lf 8265105214304626065460) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 882780298319101960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852565098911132447113276)) (node (node (lf 118759605059720) (lf 1135023667417153620) (lf 118759605059720) (lf 118759605059720)) (node (lf 1597507) (lf 9298113888429124780108) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 8560181040999756775438) (lf 794719) (lf 794719)) (lf 3440943))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 9372080975723843518480) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 882796790993436699) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 828753599491670054) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731940491) (lf 1008885487811190800) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 9371765740242601426990) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1130522267685158992) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 1071957874974769208) (lf 16443547861) (lf 16443547861))) (node (node (lf 1243039680132456466) (lf 1135014320695902262) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548349) (lf 7822338321638029361206) (lf 1548349) (lf 1548349)) (node (lf 1777879) (lf 8560172030501967134728) (lf 1777879) (lf 1777879)) (lf 1148555360443547838)) (node (node (lf 19327877136) (lf 1144052852273938467) (lf 19327877136) (lf 19327877136)) (node (lf 117111747322053) (lf 138002668584987) (lf 117111747322053) (lf 117111747322053)) (node (lf 8657838169) (lf 9076861015148939018260) (lf 8657838169) (lf 8657838169)) (lf 3277113))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 9371756731943835041836) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 138003205521456) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590572) (lf 1071947979370119206) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448974183116652550) (lf 963864884029186092) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 7896161322331974303790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 1130537662458789992) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 1098986069808808004) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 7896107289032050409536) (lf 2072765) (lf 2072765)) (node (lf 614427) (lf 936823497874341896) (lf 614427) (lf 614427)) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 6715398548333900709904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 1130538755527983112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 9002758795676143108132) (lf 1876131) (lf 1876131)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 7896107278036934131756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436399631) (lf 1130522266074546232) (lf 5436399631) (lf 5436399631)) (node (lf 8523735143) (lf 108860241657904) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398543) (lf 963877534318641198) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405158271937331252) (lf 7822284277342989189172) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103367511432038939215151174) (lf 7305649318299359805448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 9003056061838852423768) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14429642887) (lf 954875276826345539) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 972854491231944716) (lf 8389402717) (lf 8389402717)) (lf 3162391)) (node (node (lf 7046750245) (lf 7084369458605781860368) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 1130511268139532302) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 828752499980042276) (lf 7852564549) (lf 7852564549)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 8265060158517142978576) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 828744798566572054) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 9076861023945032040484) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 7822230230848925761582) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1130517868967493702) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 7969885253729721565240) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237384) (lf 864791194952532022) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558540946620442) (lf 9371954894725486215220) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 1044909887320358920) (lf 53332287348809) (lf 53332287348809)) (lf 1139548160517701820)) (node (node (lf 12617678988) (lf 1008923970718318659) (lf 12617678988) (lf 12617678988)) (node (lf 680003) (lf 9298167931624653324364) (lf 680003) (lf 680003)) (node (lf 1040479) (lf 738671705970737172) (lf 1040479) (lf 1040479)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 7527055302971760164908) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1130522264866586662) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908965) (lf 7969885243834116915238) (lf 1908965) (lf 1908965))) (node (node (lf 13758472331) (lf 1143993478645571600) (lf 13758472331) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 7896071250339426730030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 1098992666072973339) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 8560181070686570725444) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 900827140743299136) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 7896161326730020814902) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 9076680864566774104072) (lf 14564368585) (lf 14564368585)) (lf 70927023841345)) (node (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1130494775062216712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095056) (lf 82471962411030) (lf 123709958095056) (lf 123709958095056)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 91277957880799342247591950) (lf 7896026213243641315372) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 130849266073627) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 972878680487821360) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 1008913530458210348) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 1130537662727225452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 8560262136579375169606) (lf 16577896681) (lf 16577896681))) (node (node (lf 1252047979033059334) (lf 1144019869408149568) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8523358271) (lf 7822338327135587500096) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 9002983960264349253640) (lf 1810635) (lf 1810635)) (lf 3260681)) (node (node (lf 3154436103) (lf 7895990169053459496976) (lf 3154436103) (lf 3154436103)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 891802890870849572) (lf 1990891) (lf 1990891)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 8265060173910305767468) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920488879407054918) (lf 138001058365496) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718439) (lf 1062968266563715120) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 1135014320159031342) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 9371810779537410097204) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 9002749773083725561864) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 9076897092324469669996) (lf 1024123) (lf 1024123))) (node (node (lf 14563860629) (lf 1008918477656555596) (lf 14563860629) (lf 14563860629)) (node (lf 4362575921) (lf 8265060189303468556360) (lf 4362575921) (lf 4362575921)) (node (lf 15101305045) (lf 8560262104693537964044) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 3825524745) (lf 7896026197850478526480) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 1130531059349127182) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 882795695508586532) (lf 15638241445) (lf 15638241445)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 1130522263792844822) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 972868784883105830) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 900827137522073616) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 9371756733043346669614) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 1130533262130511942) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 7969930289725995352120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 7822284278442500816950) (lf 2056381) (lf 2056381)) (node (lf 1549291054346977352) (lf 7305739390291907379208) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 69826975227999)) (node (node (lf 120958896734348) (lf 1144031961552699459) (lf 120958896734348) (lf 120958896734348)) (node (lf 1728707) (lf 9298122900026426048596) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 81372450783252) (lf 17114587351) (lf 17114587351)) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 9371729710346070769708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 91268055351323) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 936839990548758566) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758505101) (lf 810742495423397932) (lf 13758505101) (lf 13758505101)) (node (lf 9002857885867424645268) (lf 7527172397661583638574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1130531064315183192) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390070) (lf 8560226106682844512324) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1220741) (lf 954868679756505152) (lf 1220741) (lf 1220741)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 1777865) (lf 8560181037701221892104) (lf 1777865) (lf 1777865)) (lf 3195139)) (node (node (lf 1400995) (lf 7379472327789397770256) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 8560262110191096102934) (lf 876647) (lf 876647)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 7379562415175108132908) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 135247849455643) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 891820483057057840) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 1144008871808360492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 9372080992216517935150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 9076428662987640897544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 1062958372301406278) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237127) (lf 954873077803057219) (lf 1237127) (lf 1237127)) (node (lf 12953575607) (lf 9371864829330008408128) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 1044909888931430408) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 127005338427527) (lf 6715425569931664982032) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 1130531059214909452) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 1062939679261065252) (lf 1990819) (lf 1990819)) (lf 3375437))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879004368910) (lf 1130517868833275972) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040960233) (lf 127551939608624) (lf 16040960233) (lf 16040960233))) (node (node (lf 5435957257) (lf 864790088998453300) (lf 5435957257) (lf 5435957257)) (node (lf 1515701) (lf 7822338320538517733428) (lf 1515701) (lf 1515701)) (node (lf 135804116164807) (lf 7231871349203642138632) (lf 135804116164807) (lf 135804116164807)) (lf 2056435)) (node (node (lf 12416360585) (lf 1135019269370642508) (lf 12416360585) (lf 12416360585)) (node (lf 8657575985) (lf 9298113886230101524552) (lf 8657575985) (lf 8657575985)) (node (lf 14832804045) (lf 738668407435853838) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 3288637449) (lf 7379562399781945344016) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614661) (lf 81367081902100) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 891802894763343908) (lf 16443547845) (lf 16443547845)) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 9298122862643030704144) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 90163174998043) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 91268055433254) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652990688889487364) (lf 954870333050617872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593222676) (lf 7822239238048180518958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 1130538759688732742) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 972878683172438072) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 1008906378532118582) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 9371810780636921724982) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 828737106817253384) (lf 123709622509769) (lf 123709622509769)) (lf 115457138711704186634616894)) (node (node (lf 14899724438) (lf 1135030264486920288) (lf 14899724438) (lf 14899724438)) (node (lf 97926090784102505085681668) (lf 9298167937122211463254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 8707691946493453205524) (lf 6510338137) (lf 6510338137)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 7822230229749414133804) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 107760394469424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 972868787567788070) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734477) (lf 918828887084392492) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508503) (lf 7896125293534955274286) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 118755846455323) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880247) (lf 1044942874280263748) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295670933) (lf 963877535526600768) (lf 14295670933) (lf 14295670933)) (node (lf 1548469) (lf 9371954895824997842998) (lf 1548469) (lf 1548469)) (node (lf 761883) (lf 9076689871766028861448) (lf 761883) (lf 761883)) (lf 3285391)) (node (node (lf 125905692565637) (lf 8264916043329066860560) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 1130533257969762312) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 7305658340891777351716) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 8265006130714777223212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 882806686598234139) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 107760730013744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973577) (lf 918829986596020270) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 9297978767246163886132) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 6125057697579801018376) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 972891877311971408) (lf 16443449529) (lf 16443449529))) (node (node (lf 14429905047) (lf 1008916280780783688) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 9371900858127027437632) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967398977738) (lf 1098953084459974664) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3457297)) (node (node (lf 8486322024707295297670) (lf 7896017190651223769104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1130485979371716622) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 90168543805476) (lf 7852597349) (lf 7852597349)) (lf 3490125))) (node (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1130531062973005892) (lf 5436448785) (lf 5436448785)) (node (lf 15973843176) (lf 135248521117744) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 963869282075697204) (lf 79724190736521) (lf 79724190736521)) (node (lf 1007677) (lf 9371864822732938641460) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 8560036922513145774088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727329366077)) (node (node (lf 101165137297544) (lf 963886881576763476) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624304824) (lf 9371954905720602493000) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810637) (lf 747675612059320334) (lf 1810637) (lf 1810637)) (lf 3506477)) (node (node (lf 7046733833) (lf 8265006115321614434320) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035271) (lf 1130511268542185492) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 9002947946860493013028) (lf 7449944167) (lf 7449944167)) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8265042144118633463824) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1130537656821645332) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 972867688056160292) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 810727102260609040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 1130538759554515012) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 9002893914660080746552) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 1135014320561684532) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 417819) (lf 9298122882434240004148) (lf 417819) (lf 417819)) (node (lf 1777753) (lf 891787497708060680) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 118759605043336) (lf 1144030862041055299) (lf 118759605043336) (lf 118759605043336)) (node (lf 565315) (lf 9371900864724097204300) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 8560262105793049591822) (lf 8523620447) (lf 8523620447)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 6641611587432091074604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1130511269750145062) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 7305793449980110340134) (lf 1908967) (lf 1908967))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 7379562416274619760686) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 1130531063778312272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 1098979472739041336) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981059645083369476) (lf 1144014369366499382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 8265060179407863906358) (lf 4362575925) (lf 4362575925)) (node (lf 15101272277) (lf 8707745983091911983112) (lf 15101272277) (lf 15101272277)) (lf 1148555359906676926)) (node (node (lf 19328139280) (lf 1144052854756982908) (lf 19328139280) (lf 19328139280)) (node (lf 117111478853765) (lf 1130481580922486792) (lf 117111478853765) (lf 117111478853765)) (node (lf 8657838161) (lf 738672805482364950) (lf 8657838161) (lf 8657838161)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 7084369473998944649260) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 138004279394352) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1098969577134391334) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956875) (lf 963877534184423468) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 8265096203806836424750) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 1130538761970434152) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 7969930297422576746566) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252030384766599174) (lf 1135012667535679552) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 8560262102494514708488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 7084333429808762830864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 137997837139976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 747687706687225892) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8265042159511796252716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 1130531062167699512) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 972891874627551280) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140957193) (lf 1008901984982138926) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 7896071253637961613364) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 7674584199774221926408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135255501242552) (lf 9076861052532334362712) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14429905047) (lf 954875284275494988) (lf 14429905047) (lf 14429905047)) (node (lf 2089151) (lf 9371954901322555981888) (lf 2089151) (lf 2089151)) (node (lf 6241820749) (lf 828739305840508940) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 3825606695) (lf 7379517363785671557136) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745221) (lf 1130512367651176462) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 7305793448880598712356) (lf 7852564517) (lf 7852564517)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 9298077826646756917264) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 1130504671606538262) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 1098968477622763556) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 864770297789153296) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 7896017207143898185774) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 972886377069330459) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 8560181064089500958776) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941221000) (lf 878307492667850806) (lf 114358941221000) (lf 114358941221000)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 1098953083654111240) (lf 53332287332425) (lf 53332287332425)) (lf 9335178535360133824700)) (node (node (lf 14765162636) (lf 1008923977362178134) (lf 14765162636) (lf 14765162636)) (node (lf 1614019) (lf 9371954907919625748556) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 7674584206371291693076) (lf 15101321431) (lf 15101321431)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7822203208151649861676) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1130531060959739942) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 8560181054193896308774) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940485) (lf 1144021517400522768) (lf 9731940485) (lf 9731940485)) (node (lf 9002857885867424759972) (lf 8265006131814288850990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 1130537660848177232) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260759) (lf 9002902928456405270596) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14295408787) (lf 918839882200670272) (lf 14295408787) (lf 14295408787)) (node (lf 8389107765) (lf 8265096208204882935862) (lf 8389107765) (lf 8389107765)) (node (lf 1777877) (lf 882780302345797640) (lf 1777877) (lf 1777877)) (lf 70927023611969)) (node (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 137997836484616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958062288) (lf 828744803398647830) (lf 123709958062288) (lf 123709958062288)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3342709) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 8264961094718503436332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 138004682096688) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1044936275599491120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745239183) (lf 1135001672419401772) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 9298122879135705120814) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 1130538762238869612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 972886379753832518) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237139) (lf 1144019866924638272) (lf 1237139) (lf 1237139)) (node (lf 4228309039) (lf 7896125303430559924288) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 9076770936559321677832) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 88859811120685952352403462) (lf 8264925050528321617936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 137998104920076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 936838887815643172) (lf 1925315) (lf 1925315)) (lf 3227975))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 9298077842039919706156) (lf 4362477615) (lf 4362477615)) (node (lf 12322848423588385046542) (lf 891820483057057819) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040911023) (lf 1071975465952673840) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1144009971319988270) (lf 5435957261) (lf 5435957261)) (node (lf 1515703) (lf 7896107282434980642868) (lf 1515703) (lf 1515703)) (node (lf 122610110881991) (lf 738665114269679624) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 1099008060041363564) (lf 1040507) (lf 1040507))) (node (node (lf 12416376969) (lf 1008918473160097859) (lf 12416376969) (lf 12416376969)) (node (lf 4362543153) (lf 9298077857433082495048) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 8707836057283482812428) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 7046897703) (lf 8264961079325340647440) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 1130533258372415502) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 7674737337554715590692) (lf 16443613413) (lf 16443613413)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1130531059885998102) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 1044926379994775590) (lf 16577847527) (lf 16577847527))) (node (node (lf 909820592747806859) (lf 918813493921603600) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93089501971846011145191444) (lf 7084369475098456277038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206673) (lf 1130534361642156102) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 936849886153408568) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 954863182198366262) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 7896071254737473241142) (lf 1564851) (lf 1564851)) (node (lf 1549291054346960968) (lf 7969822176946659196936) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 69826975227967)) (node (node (lf 12819030159) (lf 1144031966183538774) (lf 12819030159) (lf 12819030159)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 7231952420594004721684) (lf 1827031) (lf 1827031)) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 7084360466799689891884) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 137999850405926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 8560262118987189125158) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 864785697394393132) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 7822320302841473335342) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1130533263338471512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 936856483223175236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1482901) (lf 954870336271843392) (lf 1482901) (lf 1482901)) (node (lf 1581245) (lf 9298122883533751631926) (lf 1581245) (lf 1581245)) (node (lf 778333) (lf 8707754990291166740488) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 1466531) (lf 7527046280379342618640) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 1130517864806744072) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 9076861016248450646038) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 3277175) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 7527136367765052981292) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 138005219033136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 936856480001851440) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 1144021519279570988) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 630578723212591112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577667257) (lf 1071965571556163654) (lf 16577667257) (lf 16577667257))) (node (node (lf 1499287) (lf 954873085252239432) (lf 1499287) (lf 1499287)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 9076861008551869251592) (lf 1728715) (lf 1728715)) (lf 3260685)) (node (node (lf 819750800901554310) (lf 7084360451406527102992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 1130533258238197772) (lf 57729796874311) (lf 57729796874311)) (node (lf 1597603) (lf 1071946878650023972) (lf 1597603) (lf 1597603)) (lf 3391821))) (node (node (node (lf 4899086345) (lf 3441023) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 9298113870836938735660) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 972885277557686299) (lf 1712209) (lf 1712209)) (node (lf 16040960209) (lf 1108015258624950320) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398537) (lf 878307492533633076) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581241) (lf 7896125296833490157620) (lf 1581241) (lf 1581241)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (lf 2056427)) (node (node (lf 14563844233) (lf 1144026463994478659) (lf 14563844233) (lf 14563844233)) (node (lf 96718788228421268288241712) (lf 8265105225299742343240) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16980353237) (lf 7674584203072756809742) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 7046832165) (lf 7527136352371890192400) (lf 7046832165) (lf 7046832165)) (node (lf 128106595147973) (lf 81372115238932) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 7969930278730879074340) (lf 16443547813) (lf 16443547813)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9371909838938003128336) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 137999715532836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 7231952430489609371686) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797105876965343236) (lf 963849490866135056) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 108860241657883) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 1044936277210497080) (lf 16980549861) (lf 16980549861))) (node (node (lf 46732801122323) (lf 1008913531129298998) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056371) (lf 7822320307239519846454) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 7305793433487435923464) (lf 15101272279) (lf 15101272279)) (lf 115457138711704186097745982)) (node (node (lf 14899724430) (lf 1144037461594194016) (lf 14899724430) (lf 14899724430)) (node (lf 97926681079912863791333380) (lf 9371954913417183887446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8657838175) (lf 828743703887020052) (lf 8657838175) (lf 8657838175)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3260781) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 138001863180336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 9003056034351061729318) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 918841537910636588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 138003205849176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 9076861041537218084932) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925125) (lf 1008911880586788928) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 9372080996614564446262) (lf 16980091061) (lf 16980091061)) (node (lf 778267) (lf 891787501600555016) (lf 778267) (lf 778267)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 9297933711458680799248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044231) (lf 1130534357481406472) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 7674593222366639472676) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 9298023798844391161900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 1130511270958104632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 936857579513495600) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854089) (lf 954858784151855150) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 9371765743541136310324) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 738665108900970504) (lf 65426915254295) (lf 65426915254295)) (node (lf 15638143161) (lf 1044949471350030416) (lf 15638143161) (lf 15638143161))) (node (node (lf 12282159251) (lf 1135017070347386952) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 8265105220901695832128) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 738667307924226060) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 3288653861) (lf 8264952072126085890064) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 7674674287159932289060) (lf 7047258181) (lf 7047258181)) (lf 3539277))) (node (node (node (lf 13490004103) (lf 774708755769425936) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1130533261996294212) (lf 6510223433) (lf 6510223433)) (node (lf 130857723298000) (lf 7305793459875714990136) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 1008905283517022260) (lf 114908697059469) (lf 114908697059469)) (node (lf 516147) (lf 8265096207105371308084) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 9002758780282980319240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419772)) (node (node (lf 118757323341960) (lf 1008922871206674499) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953567420) (lf 9372081006510169096264) (lf 12953567420) (lf 12953567420)) (node (lf 2072797) (lf 972855590743572494) (lf 2072797) (lf 2072797)) (lf 3522861)) (node (node (lf 3825606665) (lf 9298023783451228373008) (lf 3825606665) (lf 3825606665)) (node (lf 114912455614601) (lf 1130512368053829652) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 9076734923155465437220) (lf 7986815079) (lf 7986815079)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p27216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2034430881d0f8221641d085b30d6d016e6f790051bbe05c40b48df71b1e016c6df900d1bfe1b345028e010b5e37f415980850b4a0a4c4ef500d80be136c3e58fda940b363c6fb8ddf0d9a38042d78dfd056616941498af080b705c46fb8389036618540ed81d9059e05440ae8dff0c12136c3e583b900b635dc3188a0512b2020406480268f971f2c42f880520173fa470050058c624012804c7b3101d40168028dbf1bbe401e0f38dcea00b18540d981db1b5237bc3e78aef1b521f3c6fb84dd1bbe373c1b7838116892bbe364850281530e3c2f583af076204bc0138211015203240a047cf9bbe1b4c36c852502ee37fc6fe82b31b1e138c1498aee8eb7016c1c484dd077205243e7800b10aa1d6c0625003871e0ec2800c579031d3ffe19b818c9fe700e425881130742052c3df876590be1d927c1cff31f053fc63e98ff10d6d3ff636a8dff1c021b7c6fb8fdb1ff7136c3e5885f100a3fa27fcc7c10962218440385169fef18cc3234ef98c663be27fac113029513ce3098391080213ca229c453088e15727f9c0f31b9d3fa62d285149fcf1ae42ec4fe380aa3f6a7c1cdf91fe63fa46ef8f831b7e07a46e74f838db637f436f8df71bfe06cc30a81db1eda0adc6d48fe71bde0e447f180531f053f9e3048fe69fe71b547f5482d90c220b42dd4ff1903a21627f7c1b303b51cfe39f87c69fdb217c4284f83805e3dec7c180789fd7377c7f4c1ff1b9d3f9e02a838909ba0ee43e587d110be210c3a4876700f2000c0a54fe58596076a7eec38f1fb93f8e6f483f707893e0e7c187c09fc300bc7bd4fdd809a3f727efc6151ed93f7620683b09fb70e2430484db07713f661b38fd78b3206727eac7d31f9f3f3c3124fd38c2e1b2c7e8c5cd0ce53f3e40e88389f9b3dd44184f7b870e179425783a08a0b0e441fc8f7a8a07140c2a885049f9701cc7824fc9893e14027e3c4b107413f162fa84c51ef93c261c78f0882930e241dc81491f7a1f427e1c60909c60ee216bc61d00ce0f1a16ac2d5062e0b5a7e0c03d01fa3e7a7dfc057029113ce27983c687830e441e04fbd90861d9a15ac06d07890ace15a831105653d060398f409f7705642cb85009f7304e42bc84d090a716ec359882d10c2214a7dbcfb515d60cc451b4fb586560c9c1948a428d6b17fc2ee86890c4a20c442f88510d693ece0d88047037d14c624985310b5d3ec6376856b013611043218faf844e3eb6435877b908a1dea3bfc7bd0efd3eae104824e9f5317e40e34fa7898615727d2c593033d3e8e1ae82d09e0f093c3778f069f43023406a4f9f811a02fa7cec0d5041a023411c45b1868208ca2d7c5b10a9216ba3d8c87d061a1ef43d84f9b858a3e6643b879d90ba1e727cbc38f0bea0ecc2bc84cb03213e563e6884990c221227c9c1b5041a009a7c8c23f138d3e3e1ab83789f1b006c2ec4f8b8712017c1dc484b9086212a7c4c28106453e1e0d9861b0bb13e1630d806503b13e0e430874a9f0312dc7bfc8690fe721743f94f7d871e103c7bdc04307613de62ec86f50d1e15727bbc34b06ed0e7e1c3839e9eeb217c3e546ff8dda1bfa7b9c3870bbe0f8c1cf4f718846158c21c4f6f8b320d9c3934f0b86be3c2a29dc631091a1a12220c3310c861c0a21dc43b0a7611027aec5610a1e16a2386c57b0e191cde378870b0e1a1a2c2f785d8870706c402085f7054e07121c0c383061e0e0239ac04d075913ee00687370e690f2603883c8801321c440f4001801200047ae43c9872213ec30e83c8875717ac1d54f6d83660b240ed4f6b8c2a076a7b4c6a90dc93d9e1c883fd0c260f1a39ec73d1016144a394c6f30e511e9642187a487870e441e14f65871e06c40278026909b127c2ae479787ee1d8a003c00700021e5a3afc8610ebd1cfe39f884c9ec717e402783ae9ec320743e34797824e1e5c28943c389e60fec1e14f5f87fa1d8e3098f568e831d043b14f5d8a263cdc1d04f5b9086202a7acc39107853d5e1c883c49eab1864310825e9e0b0e447aa47e79e0a1f9a0eec6f303ba186c30f87289eab18841e24f538c3e076a7a8c5731de93d3e1a08ef28283109c04b4133828204cc0134ef38af23bca7a6c575099d3d2e1c883c89e930e4431083c89e8f1f0c3aac8550ea93cd619c837e8fc321cc3f0476190861d8241ec85510791e5e79a875e8e8f1d1c3cb4f458de21c327a1c8610f813d0631081da8ff721cc3fd47458e8a1f9a3bbc8670eed200e3fd887310c51ffe41388028e871d0c3ff4f3f9006209c3d04f3d8afa3cee19b81929e73144c79bc7c11e6b21844034ef78afa3bda77cc5bb1df21efa799c57f068a064a798c79110ba21a2797c20b04bd3cb643888629df70bc477d4f2b81a2045406980269e5302ec0c94f27836a06dc1914f25841608da786c3491e193c8e78a83769e43034c0cf478f90ce1e3a78fc393072a157278ec49d09753c6e24e84e89e330a0478bc20b06760c8a78ac8650f6d3c4e19e8f11826e0642787c24f060a0b12786c27f05893c2e0ab819c9e1317d41d8476f90be1dba415c87d06ee1eee3a387ba8f171d1c3c547338e6620ac2dd4f079e021c7a782c84510f13c0e1278f0190f21e1e42287868f0321cc3c04eff822a009a77ec49f09a12196433886490e321cc4384efb86660de277cc85f10553bde05e8ef58682064a779c1390321) (q (ReplayFast.packedGroup 6 0x1f4a3edc8450fb51d76422875c8f2321743c847ab90ce1eaa39dc8670e751f5e43387d6902321cc408479990e61e6240bc84310ad1db6421876c8fdb21543f6475390c21d4a2ddc82f0b75151e40d8546902b20542a34813902e151a408c8110a8d1eb640c85468f57204c2a3430d8f560c323d4c7ad06191cee3d4830c801b1cec00647398e72003216bc39105ad377e1ee8fe2856b0e4415a4dcf83623ea2386c6f10e191cd61c78734878701c41e143ab871e0eaa10ac1b504291c8e37987228e4b1bcc39247278de61c9a0ecc1b303b110a61c98428838f06c40e341c5836207120e0c1b10381070e0d881c283af06cc0eb43ad871e0eb21d9c38f076518fe37b863e8e171bc438547098de21c22383c6f10e0d0f1e1c883c6851706dc14544a7872a129a0dfc1b1037d1c3e378870e875f0e3c1d742cf80de0b3a6d4c06f1fbd363e3798f6e99cf0e3c7b1423b889e0eba054c30f0319016e054823b00b605bc6734d77829e009a41bc0c7004d0b262ef8767131508ee1648d76846b08d4189823a901704740c042c9859202a44058df71b9e01946d4805d106e37ba164c0a9101637dc6e78065059220de31084031ead202e02d8da91b1e373c054806500ba37bc31086b31bfe137c2ff8f5707960fe46f485df0c4a20dc421880b2015363e6e780a903660b247a082b700ca18843598dff1b52137c02d81751b1e377c6f483f91ead38067bd8f370a2d37f60338f4a8ee7151c18687731031377e1c385df07ce3fca673cce71bbd262e01c898a9b7f18647ab47c780ce3c123d7c35d1e311dce41387ae83b701940d98f850c36095412c81da8d6701941d845b38f661dca164c7c7015236fc032805b1bde0b246fb83db0c0235dc1d88dff09b63f6c3e9881d1072216431280a900ca0ec46ff85b30d6e0adc3594dfb86c6067a164c2c902ee02a20edc1db058e0c8a164c2c91b9f36fc3e3cdcf03d6016a3b3cfcf0f8d0b266bb8d8f00b637bc30080a900ca0ec46ff8dfd1bee0f6c26d8fdb0fa61f4440e8843107221643b386b3056e0b247fa8da88d6702a403283b11bfe06cc02d81db0c3637ec70087130c4a16cc3594dfd815205ec6bb4df98bba1892167c1b3059e3d4a6bbcddf00b6339e1008dce89f713ec3e643b183660ec23f8c8670fe1262e1c385df1f8d217e1c4885e899313247d343a1870e0e82054c0a91b9d21460d9885090bf13741dc40a98152339a42dc1b305963d02428c2c91e810f160368f4a8763187c7f240a98406016e6e783b11bf202a4309839100b60f2c0f483c519cd211e3b985bb0f6620ba279c07109e50ec66fc80a90c260e4402d83cb076236fa41dc57509a11f3e309877187220f1603383c4876301cc1e240a99bf237bc05480510762339c031806500c236a46df8d77035618343e78ddf0dbe1b5436d8df71bfe37f426e82bf0d121adc42b88430ee2073c11f8dce8f9f02a41d88ce700ca401c6df43b18152003c00e8def00b60f2c6fc83dd07a637dc6f485eb0a5e0ec23b4c861107502a66f7805b1bf202a436f86d51bee38046ff83dd09b6339c0b782ef1b52140c2d785a5166a262c15f8f6b1b7d02a66f787691bf2377c6e780a90c2a1f3a054cdcf00b637dc1e78de91bf20f2c1ee8ce71bbe02a43e7c1e71b7d02a61c785eb00860ec41d781b303b2076c04380a90f9e1b8c34d85d90cd6192c34047cf859e06023b4cddf1bde3fac6738dcf1bf2079c6df86151bf21b4c6ff86d91bfa1a240d981db02ee0adc6c782930ed21e9c6f485eb0a5e3df23d3c5e5096a1a5a3b4cdf90db237f402d86d31bfe1a24304884710be21441db86b68eb3217c3ac414d843a178c21a8ff6828f17ac0a6400b8016051a0a6c4c71fb9037643987a70619016e6fc805b00a2037403980711b7e36a43e786df0daa1b6c6fb8dff1bfa0afc30584df0d121adc42d87b30ed205323e7c06700e636fc67381ed1bbd037602d80511bf237bc06e87cf00c601946d48dbf0c1a1b7c36a86db1bee37fc6fe84dd1fb61a2415f8ff09ac30d6c1bf4aff822612c401c81268f9f37e402d80dd1bde339c36f86d51bee38046ff8ffb1fc51f2e1b1819881bb37bc06e80651b7e18346ef80631b520ae41c4805100fe1f3c6fb84dd07721f444218767029903766ef8ce715fe339c6f787cb00a201bc0358da91aee03746f78df709ba339c7008d6100063efc2d28769201214526b0c4dd00f21d3c3d9880f1fd11f2e6ef87cb00de2bfe0f68dbe8f97377c1c480511b521b4c36c8dff1bfa182427182bd1f861a247f847c186b2066202dcdf91f06339c8028def1f06339c6fc805b0f8205bc6d4805d1ff91f066ef8def1ac2105c2088df71bd21f2c0b48d8f09621f046df900d1bfe1b3470085af1bfa0acc26985a505262bfa3e0c389036618540ed82b7059e37fc30484db0f811f2e6f78d61082e37dc6d4805d09ba18ac3e5900f0c1a36fa807cdf71c0216942d78def1b5213746ef81b303b62bbc1c08dcf06e22d7a3e5c3890f960ee26b0c0d7010e00f46b080ed1b9d016e7c18ce71bf2016c802c3910c2610141e24a0583663d0226bc6c905a9016e7c18ce71bf237bc02d86df0daa1b6c6fb8dff1bfa136c34484d702de36a226bc609071201747e187d3103a216435b82b7057e36fc0d98f6a89a7134c2a584d68f8312c401c8513100e) (ReplayFast.packedGroup 6 0xbd437240579da6002c7068041015239dc66783cb00ae01f47708101020610546c48d731dd2022c04e81bf08d63bac10081eb1d42390c15181da813b3afc6b980350016383402080a901ae3b9c10b80c5038a17dc7768f7b0f861d5404e40c58016383419d80c501cb0a940c640c581ca39da03eced300ae02a403e800b1c1a010473b8ccf08ee106480585ed1c8607140e1833b018a048e0f38ea0818b02a40058e0d054a11946c480fd0319015e2058ee100ae06946c4405788223ba4300840b1dc2002c7068041015217e40e181c506760e3c03e83cb01ae3b9c07e8d73046e3e4c6fc81110b4620cc41888350ebe3dd43f68639091636dc21581150766369425480310245002e73b800b00ae10442d840578152015c0808ee1001603f40dc82351cee35cc10c81a9018a069a0d4c06107f236fc3b1867e80af39dc02b81a78bd236da02bc00b1b12015c77081a508ca3b4c03384671ff906961fc8fe8818b05147738ed30a0613741ea8a6480af362405480d71cee040c6b98033811608640198057013a1d443ab87590eda031413781a4801706a40548ee71cee3afc3e38db703ee07cc7748ea1001604040818d891ae605d436d805701163694776829515fd002e3e38db71dce3afc73b81df1c8601940fb8ee90c2a3fbc15b81d9047a06e40548ee107c2002c6c480fd1ae608d422d821908620214531400b9dce168c05480d700161dac0d3400b80ae1d643b2800a8f8f17a473b40a98f8e02a241cc4b107411f1e0318e77199e17a4706804102de3a8410081e7201917a60fb81df03e63ba47218da91d4116c60fb8ee884a7080477440e584023a82054c0a91ae600f42d88ed300ce03947f88ee881cb16c4769806701ca13647a38f4881cb39dc3e985b11da636dc1298d8900ae3b9c73b85e907960fe41ff8ebf1dc20e1c2ef80e5140a0adc7f98f911b4917a62d887c71da516c66db82531b1202a46b9803d1dce16c42f48f191c8517a626e8057007a39dc30681eb1dd217a43e88fbd03ce3a840ba8fbf1b4917a626e83b90e720f3c7708ebf0bd608ea2d8ce770b623ba42f487d383d6390a2f4c0651e8116c66c484151ff5094e0548d73007a36dc7738e7700c2021c1e582531c8616c476984dd0c1a079c75081751b4a044c0a445b19cee10140f58ee884a701840548d73007a021c12d82531da610141ff867e84a7018412d8eeb015235cc01e8087079602346db8ee7199e017426e860707721f343e98f43107237e477484112016185475f8e0d03b217a401d839f04a610ac2d880be8e7313741ea83b881533b9c0548d890e72018404c8e77010e010c0208ebf1c1a08d410c8fcd01da26d27e6c3e107ce0f3c7708fe51dd11ce60548d8900c239dc39c8ed3080a0ffc774867f03d6096c72147399dce36dc39c83cb076a017426e8503201e3ba43008df91f9a0ee2807c0990822105475f8ee108b610c45054df99cee08040fb8ea11c1a0e0c6fc8eec8e7303b473b40a99cee036c39c80a91f23030473b807f02ea3d040cc8ea106de390c1b183591f2102a6060809901520662806cee91c86402e30a85ed113f3fbc0ec81c50f5e070a405c5f903891ce673b80db01823b9c39c8da502ea3a841b78199033637dc1ac859713ea27f428689fa8e7339dc06d808b1b6e015c04c81130062202c44f8e0d046a06a410c8881013a1d5439c489f9b6e044c77380410706021c776806709663b4c28181230712137444f800ca01317e40e150078c72137439ec73d0fa1401602081be9ffb36fc7754aff80720e1c089800d15fd3fee2328ee09ff3019c7f8c405010d3fae03390049fd311947694f499e92390a7f2cf5f1da53f7e0218411010d3f1e09b833d0afa06427a3c1eb1ced118601a808b086221cc7a380a088b7116c2a684609f0b00e47e348578cb619fa41bc115106d096e12d885690bf177c7c2463980ba217a175c2eb06f108ae191822b0c723f7a7f1c61f03b1002e00580c49fbf023c10a4fdd86b20dfa7dfc1131f7d3f3e25885129f8f12c41ce4fc39eb61f42790cfdb09b63c827d8c5db1fa93ea618981929f4f176c3124f858ece21ca7c1c8330c491ef67fc87bc9ee718647a54f7186ce3dbe2cc819e90e700d44394f6b8bca0e827b1cdd109be376a7a9c0430bd60eba7a0c19906be0d8c0eb4f29866e0642790c7d11eb6145278cc065010d378e143811a90bb21746f18dbb03d63722786c57d031d3c163f687c29bff0bbc16a4df78b26066a265c4cb1e1137be0338f58908b019c4224de98b3206824c5c619078d21ce2188f728d171ba434586e690cf029401348618ae6063a42ec85d1ba6079c6e1485d83de08046dc48578c36076242ac8551be20f346f5485587c20f546f3400d8ec2003207cc621078d038e07180f91ae9211630983c6829301740a4484386623ec20eec1b303b920be37b855c84770e3c11d482787123f0a220c6ed0881209623d8f70903b15f479447058dda1c121cdc38707350e761c3839c87470e1c1d1481b85ba3c320e7c1ab039d0ee61c483b890330d8c790471b8dde1c6a390c6ef0e411c76377871c8e331bbc38c47018dda1c02381c6ed0e051c7e377871e8f7b0f9c4c547a38f7a1e8a3d6c8270f591fde41388248fd3209c3fb47dd904e1fa23d9c8270fb91d3e3d9874e901b207440647d3903a))) (q (q (ReplayFast.packedGroup 6 0x4002838c6951685412619e90488883158c77f8440a0df0824113506d8cae115a835c49d10211c9e3388726a0d304e4267506782b60612393c3650e4d41962b98f12a0c721dc38e5061826e417282fc0b51e6541761a28190a0b709d43bc5059816a063a781c6671e061c8282bc0990319415613487789087082413688428f2f0bdc3cb505386723d12828c54b0a01413e03581d6a09b4074434504b8f220a62824c1370319411e127878b08e11a3e34784a6a08b026481a504381ba1dd411150418d460aba81fc06f03ad1de6196827f05be06ec14b8779045140f62f981c0a0771b0c3924f319e620a6281cc305053140de19b9035823a0632819c5f70be61c3a386c6570e19150e14d878d0f2a03743f48543097540c613f81bb053140be321856b0e0940b61a28f44a05715ac2205029868a3bca810c32920421edc1bb830105fe089c14d87798f221de2810c7770f1e4082813c6951dcd409608e84b8a047108c21e5021844e0c1414d501f8ae6164424b85aca03b1fcc25d41d183a23e8a326c6550c9a176280dc34d0e3940663fb847b0b51405e19786950e0140561a080b3031a04ac09a807b1f263ef2058c0710309029e05880a6a02714cc7b340a7814e009a808c7ad10d9403e7918700a01b1d1c3fc4ffd86ee3c543814f3f9e7e0b127fdcdb7086d3fce09e84d09fe316442d54ee7865e3b9c3804fe98fc211c27f2c4a102353f360f18e169f7b02cc0c68237046204d47de4fbf846e08c47dec5f303893e4609b82b09f0b127c27f4f7b81663cca7b6c1cb05853dae059818c9ecf125c2d74f49884611c27a3c2f707013d063c3879e9e7319647a24eff90da1fdc2d44ef18cb602dc11b47b18dde1ac413f87b09ddb18741e04eeb8b1a108c7704ee98cce1c7a773cf3105353b8638f87e708e13b4e0a181909d7f0bcc1c04ea18ff61f5273bc7b310f5390e3d6887a9c1b1fcc25b4df98d421c2a3d8c7b10e410d5e1ab837e9b7f1ac438e456d8a4e15b42d5478b8f161faa3ffc7ff10f536de3d9886c9b5317dc0e04da590d61f6c21e4d898166064a6b9c04b037d0bb617683809aaf17b40e04ccf838206fc2de800f03b12bfe2b9819286ab01c47ac42eb86aa0baa532c4b10a2e3d6c01c87c51071298e25880391e720e824dac5ed0082070a422c405108920d60c5855c8fa701a477f47c7893a1dca3d7c11705151ea612787870f51096e0368dbe81bf12d47b540298bf2101c11d400b81be00a4091800b1c85048e035825a8017002c0918d568f2f0cdc1bc476d81ba1dd4113476b808e070a277c5f909dd037e73b80df1c86002c0f48d568b63012c2d847598b2e067a346c68d051518f62fc804f113d0b1e0378f6c8557012c2fb82ab038909663fe84e484ab01241d641098bf2013c1d940df8016355c6c48e770052186c31e8ee90cf23b84778876b1d421db40ec867101be07d470640df999e00a430d8fef058e076412c825506463b840058d571b1239dc06f85ed20161d6415180471d7e116c0e08d7302120cd41a184311422283c39689f68edb01cc7f4476b801607fc6ab463d8016080c6ab42158c7a0852277c04f200513b627784ed0ab91d7e1fa823a8eb717ac204823a8eb3013c80544cb809a132a11dc04904751d4621e85e98fb6204a129c5eb04a516c62f68461854a0712173c0730f2d076e038876282a7184c2d84057884a18fa014ceeb0016355c02b81db1dd20b9c0148d73008e054a173ce770016355c0ff81f51d4238340278ebf0dbe0fa4773402983b63ba4014800f0016355c73b81e903fe07d40748e431d42383430a8da9009e012c7f78db71d7e369415b8053022601e43a587491e861d940a584d908c23b847b38ed309ba0b9a230c46308c23b4a2d8c3fd056911867af87631dc210042188f851dcd0b9e36f8ee684a70fdc1d741db8016076c6ab422d8c4207620edc2031ced015e0058d5700ae054e70681f51ced015e0058d5700ae390c091c1e91ced015e775800b1aae333c73b82031dd2402c039806b1da611ac6c4400b8016015c0bd8ea080af39dc02b81e71c85015e73b805704a503963f98814815317dc0e240579cee333c06281f31c19002e667800b1c1a010402b806701ca0b9c7218a05015218840ec87af038617dc372805701520b9c09140a985ce390c73b80e51dd2015c0a983ff1dc20fe475f80670016383402080a901ae333c0df82170cfe096c6c482011d42076c11684611ae50b9e0728f471dd106a62a4850082a7015c033800b1c1a01040a981c5034f16f47ab41539cee015c07281531dd1069619d8f2482a708040f58ea10247390c1738a0481cb3fac02b407d82a6046a02bc0571da602a407e81031ff6362202bc07d001638340208d7300ae071419d80e480af3b9c76980571dd20f6c300800b1c1a17e42fb8ebf1dda1b9401a8f7b0f7e3dd431c816f1b6d039603e8f25046e015c774800b1c1a010473b87d306320c7403281d703b20b9c16985c902a23e4a02bc0571da6002c70680a91dce03941e783d51d7e3b842488ce681cb333c0058e0d018a390c02085ed038a02a473b81a51b1203f4091807d0676002c0728e0c834b3b4c667800b1c1a0314721860d0152035c7738e77047e1d6c0f38db702de3a82062c04100ca402a04ec5ed038501f60058e0d008206fc0e185ed0bee) (ReplayFast.packedGroup 6 0x3c0a8b5c09b0c86089277dc839062e3bea8b4c20922c910f6113876d0efa15143d9843c848b15ec122470f84e609b452e42458cae1c3a06ec34f10e21e6412280dc9dfb082411045418a323bf2274c5890fc21fec238854109d1459e29a86310dd14596198902f1f5a43528b1c1fb1c2d44de89b82d2a2c315642a784cea2b3166478f4fcda2b2374c7e68d0ca2b345640f881fd1b71457e333847d1dd53b862c68ee08e6f1bc48628d8f0b32185c39b515d84f609c4557515b9a2238740f18ddca2b3337c0f28cf0a2af154c0558096a2ab07fc10181e91c45454e0f38cf4a2a3189c373514f9aaa07dc677514d8a4a140a8a5c28105a1452668880611b01451e0ce8069033d04fe19d813f017206328a2c863228721c46df5141823644fe2a8819ca27b3e840cc513ba2722ec41008bbaa2732ebc61c8205188d44ae8958d00a1b715e486d51378c3e01ac0ec40d981b2359a89ac4a70ab944a61a99128a267389468081f91b8d44a6333858d22523c04390513180ca3fba897c4af1d1144b668890e71c3944a63339128a25733bc0f28d54a253030c12841dd8b320d9c0ee5119a2322cea787c5991b1e43140ce819f0cc21ab40a280c11e1d1c6e19587008d4714fc38e42af867e1a8c8608651055d0916122871aa24f163438e5125862e441a891c52502b2060206cc0d91a394486318841ea23f1904113511d8cb243026f4c65b046919a66c786691bd11cde78f8736a2370c6411c511983962b4288bc6610d5a4392774c58d1dd13c5e1b38599221d1a76030806902fd04a60b9819c824b1a7441c40038252000c092491b85c2246a788c33b06c6412478880ab017215242a788191e2e009a6bbc1551aed445603080869edf0d9c0608f6ea227053c7f2510d8f321e040e582e122190c1628d849f1f710916182824505853c5e1418f16a203034c8805111a05636dc871510fa20e4122886cf6d060a0922885c48d10ad4426344873ea20f067c04690e8a20b024c8745103826204fc01346c38d864312871c56b0c86438a213c42721d107760ee806b1edd44060688026a1ff04b4013473f8e7e037a157c2af0562012c0e150fd919223342ec50fb88be101c22e50f985c2247a317c62f0d0943de1368209066215ac321809b21aa1df43d99022a1e706448798192a1eb09cc13c8a32a1db0d2c87650f3808a02fa878c193032201147cf50ef8c621a0a876c349154143ae1c783910831083e10785d8a1d306740cf806901a90ece02483b29bfb10846fe8418a1cf01940eb452d874a14b4269429f853e0c8a872c5990e4543362bc90cca1c7026c811c47d2045435632190d4a0d314b483450e18cc2363a86fc35f064543763bd906e9da70cf476950db8676050c05e8194a1b31af433550d78d7a1b1c2ec50d58136089a869c7b30ef942fe19e8190a02b082c119466b8cd619bc2ec4127a192405201bc037024d42ee1f990bea123105485d47bd87ce1ef278dc5831e353e9e2fe8fa6a0fb127c83e508188f642427c8c58d210120e619e8f908e73017439c4039807220e26dfc3511b7d430619f90c0a17b019c85e50958bee425280bc569202d3f861f48fe081bf00e406f502f866240ba6c4c3411b113b4e2bc8ed2904f017441342a1866e3bca117c5f3045d045e1508116a013013c8044f5388223d4a07cc07301f1373e0278dcea1a30d648415039a0720882867c193212602fa866c191032602340994dbf8b1636fa865c6bd0d8e192a864c0b32091431e05a9072806319c46c7400d811600c40064f1b8a123c6a862c59906ce1c922a3c4230ace151a7f9c6a91fe5430e0ab835f05a1430635187089fbb0ce47ee50a18afa064a270c4e10f553f9e35f8fe69bd30d9c2cc8d8f0e4a19b47f3445186ce37a2117c047045e071a222c44508a2157217ec5ef21410bee17e82fb1025421e2c4849d210e139a093c4b3052a049a08bc1170d1942fe2ef87671fc142f61ff90ae8f9f10443e750bb89223c6231ec0650c3e18f27c6c01d1f19427e204909ea1730fd484f444d889a339a85ac04721691e9e36e870a8e7f1cfc3d350b782ba060285ac5f3045e070a859c2ef1fdd42c636f82b0a15f040c01e8086a15b14ac20f50ab9e0a0e7a116c073045942a61d88500801b003409350a78d8213f25b8c5f10086102c5b850a58d321c2a851c8a30a122272850c6351f0d427e2f88b70a13b17c42038b71889a0eba076c71316e100ce076803281b7022c06d80a0a0ef186c83b81d8a13721047b0839e9feb014c7fa50998c2a076284bc4f105a51cf626d873d1fb5425615381c0a0ef19bc7ab464b8c96194c2ec4649868a15fc83b8f450d321922849cf33008a41720b2c16102ca009a848c5632045192632886490bb1420610480c32101059e1af859702ce0672847cf330afe0d140c8804507663e5c328870ea11b184c7a5508b86be055c0cc50898b2e05640cd508788de42163a28800a107165c0ac819ca10309b483fc3530cce3c1a17cc34503223ccc7798045025624cc49b8b4d015a009a114c35f02c60662112c22905f2089283ec51b20d141ee28384baa03b40743ec4da58ad63694817505d8afe4172837c32904d641ba83cc57f20ef0d1438545cd8b9a1aaa816c57f205941d62fb81c6a0c315fc83042658d821654392426184ca0c6413050738272)) (q (ReplayFast.packedGroup 6 0x426e21a803521360532913c03d217a4454749922588d6360a68ac6d51d121b4c74e861107963452911ce93079e3a22740ce8b079e3a0275bceb7079e3b2a910c3b71a65487e72884af1c9136662578d98a43b0d9c0ce4845908a3a4a897d12f1d4d34561e783e91a29486e796901a9a2b34743b88e929a2738c41e78e2a99ef34141e78d0699eb344c1e78d1499cb33dc1e78cf499c7338c1e78ce49ec30f4c6f543a39ec20e8a90cc5750999485e07c86c9140938062578e009a9335246a886fb1a9948566fa83cf1bd9484e17b9166a40f0d8c2cc8f71033a053c88051138376016a80ac3430cae4052826d0170d2a413284cc06b213141a690383eb07be395277dc1bf0382003c2de8fee8e6f0d1439b42f185e23bea81cc57920d119761a1865c825f04bc8894ee986a63ba27dec32d20710be62bf82f88f630d443d8483786823ef2034c069106d48461a88a96a2ab37048aa51538d9213f26a3c34d06960d245524aef9a460f8c6a3415d82ba2bba5bcd15316f214245ba51538a1a143c5ca4e13825a2564284895692fb14d429283c6825b1434287897c80fb04b403e4d099a12078c7094e1fa2a6387c0f48d12a2a707fc8a944c5898a0ac2907d02b1365483631085d8a4172d6c2848b6088ab01241d743b388aa0eca904cd1307a23452903ce5b07a6398a8f3d1e71cd6342c1028e4ca3e3348c8f88d469a1b343468283d11a0d48162de83c68aaf155c2a684d0a40709b4530520184e609e451a51ff84ea09ec4e051fd813636928fdc01f002602fa8fcc6a909a933e60ef81f519f147ce0d891f2a3ef14d420f429f9f9a0a7c6238baf227707c46105139a27644e28fac3eb1d6544ee89d81ff0406319a68cd103032133c668c8cf0a3df47bc75c83d31d9947ce0da8232a3e30f4469951ef87be0fac75551ed8ac615845a651eb8be6197a8bcd1791f3d01f6252807ca3d3158c2b08a08a3cf479c0ff82011a8d479e68b82031d3147962bf8f33011a433a8f1c9c113a609ac50049678ac615844b351559ba238540f18d0a9a33455468c81eb040233ca68cd15519fa079c68c4dc19b8233ec0ef8ce89b8307d40f48dc0850715f422b407d850601f287fc5650ac6283a2f8c04521fd0ece2f883b2a3c300fc87f51df80ce010404342a38082445214fc2a3053d385e70b91df03ca07f467d51df99d207c46e04e179c06351c0f18e3699e3477c7088e17040a33c28efd1df1a1a07bc68151df83e207b472751d782b2148c27f514b80d201ac8a549b7939209ac4db51d1a3ae47428eec5650ac62d4a8e8d1d1145609dc4e351d784f6475a850c0b52141087e7368d65043e374274dce4d1c42090474d4f6d869e3db28edc5650ac615845c251d98a96046a8ebc26f04ea26b28eac58309c9369632183311b49474e104843ca3a309c413489b2a32b15e46c4469b8d3646528e7c2690412092a8e6d009207a3ecc22d42c38f3a0b0a8e5cf2d0e0546c67d98d730319358619b8d60a0fb15e483e4dcf9b9e071c2f984568233046419151a18af2133a8bfc3670de60d147938736a2db02e4166c13503190466166811881b303646c14011802245b21adc35b23411a7e14583228cbb197434f870882330464348c69105153f462c680c31fa10a3e810828f0ed93e661a886b122fe3e647b641d7a0ba04ac8d8908a80df075c873806f02f915de2bb84cca393030484551c78d2a39ea8d9c57d026a46ca415c82b1b7d471619582dd202e3c5678a8f76a387056c0308184a38300f40be51bf9dee2be28dec35122fd3f262cb8fc8a3770264799433986720baa8dcc2471c3946de193829aa36b012c11851b38176063a8d8d09322011a8e0ab818081bb21c437786a301b946be1958702a35b342c68683db1a0d469e35d86c50c993de630e8f78884f154c21345bf8b7a16fa852c20904da45ba7e8c667234d1e0e19787048b8f171c7e8473b8686429200cc01f0032035229fc24f208e1e0c29f873aa35709fc14c517f8b1645fa2dfc5bf0ce546a629286c90dcd267e4cf89989bf315dc6fc51a7884611f423851a5850e0b4a8d1c35923430cd41bf504b86920d3459e430da0960c328cfc6130bb12fde18882d297eb2fd45fb873a84af0b7459e421584ae08527cdc3510d623e6c6df5137a116055c89b90c28603011c128c5ed0389093612883010499135e364815d09ae08b48a6519d829e0a2a8cdc1fd1d3d202e027880aa333018406a5197a32e2b6c1718b18a32f0b7c1708ae8a32b1a942ec5193846e08cc8c8c0470151463e4178f8ca31b0ca411351718a6a1082156d17100820ab28c5c1370ed641228c4c43b1b6e40aa8c3c1ef1a0146165e186fb1779460e2328d82828308440568140a3030e5c21f4f4d8e5a2a0a0e8c3a51e99058e0b181d09cbf0edc72f4fad92861cb44d1499f927e1cb44cf46ff9f5a1bfa8b8c2ad22e2070a890c535224145fe3588720a2fb058c0af8026a2f745dc037825ca2f3011402382b2a2ef098c12e861b1fdd45d62cc9106909b15d4426517386ce441a8b6c00f01a9085604982148e6f15fc81687370c6a363a3ffc7ff09c925b64b68971004d40ee354857922d91dae8b8876b05590d861b0903aa2e30ab42fb82b0a2df0d4c06186670b1a11f487ac423208d437e14090de8e1f43d43878aaea2db050c2a04f038b1a) (ReplayFast.packedGroup 6 0x18f66238c67062a0c6c1bc836f152d16d62aa831b0339155e615805f191915062aa831b033d144e30c867289ef1bdc37a81b1071e17e42ec44f58c02180c61444c3992631f41e98bba888f177c2ee8c84874710bc2f190ab09150bce7ea863884a71cbc80d421d85e63e3a109c4db0c121ada0d2c2930e7d05361b1819d1e56067a079c2a72321036680384dd0b6e144c34b8849100d022e269849f02d213342a48f8480cb022c1298d3e80af13dc7764015879618b436686110da6019400b800f002a0364026804301e6485c0ec8fef029a435c33d86790426015c31f8557075503ce01d806501b2010c36a804f01e505360a681a51d9e0f6476e41a587ba0fbc765414d9aa235141ea8d3e81e744cc0f681e119dd03a60a68ecb1d620f8476740d980ca0f2c01d86d301b20104074921701e607cc10740e980ca03641e580410da6003c01d81a501d203ca107ce711cca0f3c72e41a58c223d5a06cc6110796019400786d3011608747ab825280cb18b430883cb0da601940d286cd0076036436a821d04a6485c1078e1f1cb9083e1f4820f1c79094e75883e91d9d087601d8d3f1a223f2c0f38d00834b1b4c30886cd0c5a00ec03280d9034a354476782e703da38f2107c1e91ce106961e5862d0da61844366803b00ca03640d283ef0c5a400c1d785750076083c221821d03fe399210ec62d0c223bb43b186bb09ea13dc8c7420f83fe39a20d2cd3f05ce340401d81e71a2103661e5808b071e400c1d784a9085603641ea83dd1aba35143ad909f0cf2335c6ac8d111ab608742f086330c8e20fc42581f319de06c412881c3051a0cec34b82370d0e083a06ccd5103fe39c2045c08b1aa20f4c75d408b879e0f74697406580761b4c045806501b20f3c6458e5d03e6079c6f680c51c5505360a68ebb079a3b720a6c3b507aa3ada079d2151c0d03a60f081f31a263852032c08b0c220f2c01d86d301d21dc41e58eb11d9e0f8475b90af1cca01940f38e3081d3022c36686d301d23ac47678ed91ad617941f084af006a3adc33d86791cca3b5476b814d086a0e8c42040e98c220f2c3b840a1923624fa045c62d079600ec1c79003075e022c07480f3014226d412981f30349028624885750c5a184432d845d0d0208d421281b1014103ce7fc8f191c6203cc01d444582260032074c08b079603a20d2c7cf1cc903a63ad862d075e0e3c308803b034a02dc07489b504a607cc1cdc1e11c39094e3e78df4834b3fe478c8e3101e7079c732408b8da600ec04580d981b239c2074c1b300ca44c47f186bd219619ac34040d9997e079c0f98e3d018a381a050cfe704a20694339408b87960f540458cb30076036402d863d014238d206cc1f31cd102860f38e68811718b41d780750076424433c84911fbe44540458e4508d635f2045c1e7229211ac73c403b8c5a1b543698e9d0076022c1e580a1075e036468e87cf1d260f5474b867909223a9488a922481b30f7474982e71ca607a471240a19d3a003c0218d1d07de0f7474b8f5f1d25022e01d86d50d9a3a9c3698e9d0c5a022c68e84110b6a028406c8daf00c63d4c2158fdf09223a5c2d1851709161fb440440d98daa00ec0458d1d0f9e3a4c31686d31d3a1b3475384110b6a0e3c30880d900ca3894306900681b3401c30686071c4a3a940d9913121b23f8a050c6d50076022c68e87cf1d2618b43698e9d0d9a3a9c20885b50086035c78c8e250c1a02848038dae8143035c01d86d5011634740318fde81171b540798daf00a602846b3802b011601e40748e5281171b4c36a8e9d01e636bc0458e9309ba00ec3668ea70c5a1d243a68f751eb60e6c31c85131c4a181c2da8ea508123a5c091918281431b540458e9300761d6c74b91830daa00ec3ad8e970da63a740798daf01163a4c26e86cd1d4e18b431885b50b7220147ba839b0e72389430381231d49022e36a803b0c220fdc04580a10eb63a5c07082b51b05028603a8d6701b203ac0a98e9681171b5401d86d300ea03cc6d7884504a610ac029862d088a3a5c3af90b902a6359c7518d830056022c03c874b0ea6028410e8e52888b1b4c30886cd0daa18b401d80f307ee01d4422825308ee15048018c6d088a111c70084c8888b00ec31683f70da61b3436a807501e62114801861104a61504261857518da34542228e0189ee0f0268ac62d0c2211747768763084a1aec7c6454180ea211480185750a820f02422c04d030516d625484b3200601346cf40f38daa0b3c71286d503d2394a01dc6d50076347472980f30b6916e626e85128b6b1b547298e890da63a743668ea7007634747f087c90e9e00bc68a81e91c4a01e402982cf1b5d00ee36a8e530daa1b4c74e909b1d2e168c01d439b8c1a3e2a01dc6cd0daa1b4c74e912f1d4e3a242f28d1521363a5c01d8d6708620e6c3e187ed01e2122a01dc6d521363a5c68a86cd1d121b4c74e803d0b6a3a8c75390b51bca00ec2d18e008b6b1b5484d8e971a2a1b347538e890bca1b4c74e912f085e0e6c3e187c5107a212c91386470b721a5c14685b504a237922dac6cd0daa1b4c74e912f1d4e3a242f28d1521363a5c217839b0f8620f491386470b6a1efc7ba861103be389416791311b5e1b2439c8844a44f085c10d89b51bc9426e68a86d50d9a3a9c74485e5082a19ec33c8ea31d4a426c6b38103244d)))) (q (q (ReplayFast.packedGroup 6 0x84e61381eb187d000616884470c02000c22b80010c721f4440b8647095e12cc6438bfd0d12084c15b82bd2262317c2de82468c8f000c803400185a2111c22b80030c8e05bc60d8c11095e136c000873c8c8f0b44283844708ae03fc37244578c020b4400186b3059e115c31c8c0f0402302a22bc60100063f52168c2d108ad11a6635820118a50b4623482d10c8e03fc66383c3178a080c62b46478dae11a607f8cb50c0232d42348c7900060e0c65d864702ea300a323c5df0a8116d65d98203187d0b4622b82d102e616d231ecbc3175215063b380de89873f5441342d181fe32d422b82d108d32ee41018c4488af03fc22b8cb518ca0804622446188d2204222bc0ff078644e2180cc5f040230fa168cc790bbe182400183831976189441988311e863dd44258827180605a460a42478096118207fc63101fe189c2f680030dee1bd418a831b0de21bcc0d885d9048e257c44a896306020bd41bd892d04f61cb462d40ff8a8203fc18a854f0325091e2f686f706421bd418a81b10bb219ec00b82370385028e2f686f70dea010420a89b500a2021c3138f8c80a30c8418a8246801b18ac2ec4003801a0f2c0988ce705a2000c051862700a1028e05183d907a631d2051cbb7079a2eca028c00d079604c467382d100a21d2c00185ed0ec61b7c36c81b10dea1bdc2ec831506361bc433d837b01462ebc5d8918506e22522168c00d079604c46738051000617b43a586d30ebe1bdc37a86f10de606c45da8c7307ca323433c8c9719421c4c16886150bb21b6433d89ab19361bec64a42d1801a0f2c0988ce700a22ed43a681e91881028e1e98c3f03fe317a015c55b0a9e116485a845680530c542a7831f0ab21aa485884d080070b4400680510796130c5dd8c932012202c67384ef07ba0f6410b828d085612a44038ca70052131c5ea8c050056039c05180030ec21d5a168c051001a0b4480483cb19ce202c86d84ee85a320245da83d1176504c618a85550636153c0d881911dee064c40e80ad2362070c09885c3228e009a123c103046d06862318bf080c7018c0d04059908a4022006c00d00c6018418d8555034100360208051001a170c0e283cb010e0e3c3238315063e091c34382b50db2324c63e83cd194d00361e58041010e0c842ad8315063e003402c86af05a218f440546af80820f2c028855b0642021c0068059048e0f0e0bb83150a9e0642037c1e7185501668578101012d003602083cb010e0144190831506360c7c2ac81b1004e04441e182d1215e0404331828d23c2046c0b78151055a45dc11b806f16e200346228c6503ce30b2006c6af18522f445f38c7317fe06ac02c838709620032357c3cf184e30fc0f38c5e85a30f2c028854f0ab2091c4058ff309dd091e12382d119220f3465242d187c20f3c646424798e631d41ea8c7880a30f2c16882470082019c8ef83910642156c0d88051217a040404b80270cc601f46f7466386420c540df81c50be608da1e1c17102ee046a028c3cb00a20b4412385b306360c7c1e1874902e205ec6368c5f03de309a1e1c3cb05a2091c8ef8321062a0f0a31ecfc5056916ce8ef802d06420c5463e83c3a0123bc467342d180a200b41688c7d05b300b40d885f91796335a168c0510796080c0f882d11f96309a168c1b10bf22f2c6104247836201445d985f9034f2f2c5d6802d0b662eea028c3910dee0c842ad86f50aaa0c6c2a786f3063e06c41c383c30bbe0fac0d38bcb1ef217642fd861905a20144038806d00ce0efc5d582d904ce2e9c5d68bc5177e0afc12381ab153e2a940e786630d5e211a168c3c307d606c40d38bcb07960f9c1f182d10b772eb42d9c1eb175d0b460d8839117960c842ad831f0ab201048ef81c305a205c40bb811b004e029c04b810109e3310c0f58c2a85a331140f58c2c856b05dc12dc17b0561069e1e183e707d60f2c2fb85f30b7a177c1c3831b063e0ad40d3805100e201cc0338bab175a2ee45de8bc3174e180c12d8bbf0c66091c2d98bc50dae0b4427845b383561a2415f85bb0b66073a1e1c02d07960f0c5dd8067034e00b41e18bbb0796019c02091df07221bdc2ad86f50aaa0c6c2a7831f03622f2c7bc85d9038a30bc66386191916329c1f08cb502e205ec60b82d318ce0af431e4c8b83560a341c383210ab60c7c2ac810102062fb45ea809700b2009c8f08111023630140068171096232d2016c1b10bda00b21e1c3e907ca0f2c6538cb519160f0c65f8a0519af30bc0f48c46997f1b5c18d831f1f960b62645c3cb0786319c18d831f18da07b461744f18dea1bcc30e84f098db281484b80f8834b331463e8cc7180a1a240d24bcb8dee1bd41c8920c92372d8c3338aac898b13bc26384c490970f4406f4845809e0c8418a88448a271bdc379851284b71bdc190831b0de6186412d825d0ce52116014909d046d00b637b86f50722467a015c02b005a2f2a420c4c509dd20fe21a839e89e313c4365480987be0fac6394807996a0f7c5dc476399160f4c5e3475f978a32741e98c868e9b2eb461483d3184d1d2e3a58bb919220f4c63c474b8e962ecc1ee8c728e970f3c1f48bb48e931d2463c83e319491d261f383ed18e91a1e34383d707c631ca343cc8d07a231d2323c555063618fa11dc23b046d18f66238c2f06420c6c12f8cc3048218f231fc101033d) (q (ReplayFast.packedGroup 6 0x2f2c6238c2f03d22eec020806707fe477c64581c4807306c407b8bcb0be63f2c1ff803881ef155418d80f3184207c40068bae81e7155418d81eb04062eb4006c3ff0c7e477a002c001036232340168ca7000a32a42f98bcb09e100160008c8d005a329c07f8001191a00b465380f3195e003410b8c750bbe2e9400186eb01ee30ac502807310a20adc1658c1319621a242ff80051956310c31288311fda1adc26c84df131632942018203176d00162ff86890bbe0e1c3198fa70d6a20cc41887170e2a1da47a1882d1fda3fdc32281ad000a06bc35b842d08661bf43e383a081ef0004646802d194e03cc657800d042e31d42ef8003030606f40d2814d195618cc7d388330ed203dc322414d872215540d8814d0a2506960168ca70c06177c00185411801060e0168ca70c0606ac2ef83870722000c37b855b0dea15542a781b11ef2091c2ec8cb11802186434480df1df232aa079c001191a00b465386f50de206c42fb82ab179603cc06cc6dd01b103ce61581ef18c500360008c8d005a329c0158003062a0c7c0d8800d17a603f465480f3195e17dc15590951b522f2c1568c2b03e22eda079c0f301fd03f637b86f123d503ce63a85df086a060c7a1883301ee03f436b80f281fb1a4c63a854f0de2156465284cd095e2e1207bc6fb196503ce65885ff0c4900360008c8d005a329c63a8003008e3ecc0e1828d0bee32bc00682a5000e3002006c001191a00b407f8ca6800f177c06f873f1e8616dc7c1400180020b2407b8007194e003465780fd01e503fe6318201188503f600190b50be6310c101820103d62edc6318c2b00821acc123866319620b4460040f38002001c33f80f700020b240038ca70bbe18040018c43040608040f58bb718c630ac359861b19620b1c2618c12801b310c1018201176e0e0c631400781ee0b2400080030bda00341558c01000e1b648b0400d800203dc00185ed01e619d4655846b17d21bdc37a81b1001a18540358fef0bb2005c0e282e91966310c18a831b01f9003607b8001195e03cc33a8cab18860b2400183210636153c2ac8c2b04be09040f38c630b62300426a84b5156e238400640f380021a0407b8001195217b400186f706421bd418a831b0362183c2ec8017013a310c11b8cb301e603f6631837b06e218c449640f381ee0b24000854f0de215642d880f31802135465784b50df6261207bc6f70dea06c407b80fd0bda0de207ec2c901fa10bc21880ff198242d45ea40ff81ee0b2407e843105e6069485a80fe834b03dc16480fd086211a207ec0f7034a03f485a8bd508ca0bcc5e440fd834a03dc00083b50b6a311c5ea846517da048c61781e903ce2eec63380fd05ca0a8a2dac0f7034a11a617984650c02000c5f7844717c2186c1018201174e2f8c35982c717e62f747d8882685e700041da812308ae011c2348c21040608045d682f3184511a60238001076a07c40f581ef175e30e4179c06101fa0bca22bcbcf03d62f320d2c1a500021a120d2c2c908ca00d407b80030be6115c6238cc901e206945f68123185d069616480010056000c2a786f10de615640f481e71776319c1c18247034a331426a8c05073e12d43e18b87170a1fb4395848a888f2fb45f081eb17bd03de16480010056000c37b86f10362118c07b8ccb216a17cc32f8bd90862111c66184578c02217a223c6f506fa189c326437d8c62254a07bc4630592000c2f1842f06fa2efc02a802f073e1f243a78c4f01ee01e21bec641000219fc180c04106020942168c28d22110b260008c7505920b4463e85ed03621bd437b83798c1e176400b81c50603153c78942f3810e0b960bd841885a3000463a846308ca32045f2812304250b262318c80800f1bd437886ab0db21b341468ca5196212c4003400d8dee1bd40d8800c834b177c2f28cc4830700d441f40ff88ca2f22006c5ed0019014631890ea80030b4428380ff00061bd4378800100a231f45dd8055034a17dc1559161180a1aac25882a703061cf46338cc703da0b3c61741a581fe014463e800117760b440018cc5095e3f843df87c51eea3d6c6ef85b9198e305c1678cd680a300042da80ff05a2141c00086f50de244e402885f70556036615391610d55014607f82d10002180489c85df000601442f982470c7a080c85d8c5280a30b4428385590a9e133407f8001076a1074300800300a22f0c1018c5280a300e437884af16ea1bec85d8bc680732ef41018c4a80030b4407f800105560e0c01c80d900a22fec1008bf881b303fc168800105560e0c180803880a3000c07f82d100020aac1c180390c020b2201cc50722c231f460284b10071001e26d80070e7900e66338507062a155418d854f19920df42d585a506e62d62000c04105a2141c07f80030dea0c542a786f3063e1564266800118fa33142f284af05e6319c06c8c1702d20ac460281a5038a06fc01c8a63052616f42f987c514ca136436580510f4a0adc4ed81a305c9036663384af0bca141c1da83150aaa0c6c2ac814509ba13fc06c82e306f22d5a179c5e5000605d460280390f8a3d6c0b78c1709ba3f3a000c2d1000618042238001190a0bcc31c8c1902de000423442f380061f347a18039180e05d42344001888e1804168800305e6000422b86478c8e308c1008c208c8f07bc0f58c3888af05bc60481eb1815) (ReplayFast.packedGroup 6 0x2c0068407098900360148005001a329a014c00b0002202c18a831f081a051c420400d800a00a40068cae8053002c0028c6300023f141028bb6801b002c0028c63000213dc4059009062a0c7c34982b1098e13bc084800d1956186c0f78c2a801b188c330910a8017001400084f70bf6202c00182a7001a00a465785dd0c4a00a4002800110160a9c657800d09ee002c30f8cb10bba1a242fc828d1066212434b84a91efa2edc1018c4280530164000400d800213dc0058615000a40244228ca6801700140009009108a002c36f8ca6801700140009009108a13c2002c00110160c5418f800d000a002c7e284c704b5002e014800109ee002c015861f0c8d00ae00580050052188c01580008017001400680010bf2153c2ac838301bd00160148623000240242fc838f0dee1bd42778109000a3e1c88540058002042427780290c4640248858001021217e40068f7d000a4024005865b196d002e00085f9001a141427b8617021200a400285fb2012000c00583830c8d002e005865b1999002e2ee86250cb620c464a8c3100163dd402f8fda805b1a247ed8f950d2d00a60068005000217e4804854f0ab200b4208840f198200a41c1824709a2196c0844029801a00040168411188e00a464985f9071e1bdc37a8c6703ce30bc7c38038805b000440584ef005a04f418a831f0d520ac2016c00109de339c00685f90ab20e0c123817b107500a6000839707f216ca006c001001a00b401482d9000213dc6498615188207a46144029805a003407b81b1000217e45e58623005200b6000800d0bf206c40d38bb4801b11dc37b8001071e1bd42fc800d1f0e13dc30a8682801b000427b800d076a001423b9009005a183c660865b013a339a016c005000240242318ccb198618c432d8ce68053036c405400d8c46000440580db0b75001623b800109ee19040028029005a00345da8005005200b45dd8baf0082001401680010bf20e3c37b86f51f0e0362016c029000240243208321062a08dc27b80ed005a186c0278c9301463102027c02d000240243208321062a08dc02784f70c3600a42328446805b0004804864106420c5411b802d01e2013e000880b009e0e3c18f85590362018a016c001201219041908315046e03b40168c9681db000480483f923be02dc673402d8c8200048048321062a08dc000802d07f2202c027838f063e15640d8846717ce018e030808d1eca35dc2f8811a805b00048048ce7016e018a014c001000a13dc405802d0c1e03b420884ef027a00a2078c465034103b65da80d988c62efa015cf6910150016320800508ee000427b802b000213dc313800120120c8418a823700ea11dc27b85550636107c33f8ce70cde036206fc24709a1036e03a8321063644e4101829e81b302dc883400580020014320852b0a76042204ed0ad021100e62318cc2805700b4006c6190cfd0016000813119cd00060028477001a01d4000802d005618840398fcb1e961484210402b801a000401681a519ad00060008039001a0004639802f000a11dc0158003036217b406c8c950bc610bc1cf87c3107a027410b8ff701b6325a04ec00118e6001406c8c95085e003401780030bc60e7c3df85ed070e1bdc37a81b11aae027400b85d90c2a060c6148c9b03da0a9c630400d8002003401683011769036e37b86f50c1e0df42ec40d9800200b463985ed000a11dc01580030dee1bd437981b1216a19d45e88c97086232841be85d90c2218a40768c9c801b00340008039800a324c01c800118e6177c00284770056000c85a80fd17a2310410b8035086221cc3e18f430eaa20cc06d8be70146048c64b85fd0c49028e0f58c28801b06c405180df001a2ef42f98bcb0b7501060f58bac801b001423b8067001a0f0c0208ccb0c32312c0f58c31040231a406c8dfd131501061c886f70dea06c42f98bcb0bb2186462781eb186500360d8800d18fe17cc5e58212801b000c2fe80050bbe18944198f4310e6019c02083910362003485a85f31796115a006c3150a9e2f5c006846717dd037e0518391000a11dc01580030dee0c8437a831b0362330463e8bbb216a17cc5ea8bcb0bb2311c2188c2f0c3203c4661825f04822ad404289c881b315542ac88512151028e0028641007311dc342400d811a009c0958190800b000400280390c8203cc06c80a3192600345dd40a3805a028c5da40d981e6001401c800100061bdc37a854f0de215640d880ff18e6324c1c385e30bda05342d880d917fe135464d80df096a1efc0c185d9130a1bec65041838bf6183c3088615192e327461486330d1206ac399414d8002318400081ff188103fe00280f3005a311c03a913903d2060c61740f3800a0534311800101e603fc6308201188103fe006913881e703fc0068baf030603ca07fc0390bb600040018bb501fe3d0c41986250bfe13d43598c9c829b000407b8005029a060c0d2c2032275053603a814c81b31bd437885f705560362031c0410aaa0c6c88a8063010d00362aa831b0019060e2aa85590c422814039885105963d5c7a583fb0a010536311913881ff000463980030706326c06f817517fd00e60008003007231cc64a85f3188219ec64980ff176a01040e2828d040231841c182a51936001c5ff40ff8cf6324c07bc203188100e60d88391005a00e463e8cc10be6))) (q (q (ReplayFast.packedGroup 6 0x28c1f38391079e0f84764838f01d203b41b98e8a81470e441c780e90006036c05180ed805a000c1c8838f02de05d436d86d50a06134c2d780f28147028c1b88e5507aa395a06dc391071e036c75683ed1d51036e1ed83d51d69028e1c8838f1d020f5473f409d86c6420a032c931073224da01cc5490321000e2e485c30722007400b80030002071404e82f500723a3444f81e71c5900e62e180170006071400e802d0796019417a809d03860cec0008087014642bc08086790cf60e0401c8f2501b6079c74e8e9b06ea236a06dce3908d635ea051c017003a000c04e85c3038a172417a80a3079a000474a889f03ce38ca051c5c3002e1724000801d071e3a0c44f81e71c51019604e80030002005c00e85c90b860e3c44f80651d7207ac7144065805a005c00e83cb010e0e3c0518065020242bc00180010b86172444f809d038a0a341c283d11c6e35b46c381ab00be079c74c816f07060a946da8ee51b4612d422240a3802e000c000801d0b8617241c8889f013a3b340f58e2c813b0e441c7809d01b6398204ec017003a00b41e5808707220e3c730809d020219e46bf846b1cdd000e1c880031cc20e440018df10b920e4400e81df03e638b48598e8c80070e3c00180a301b739ac1e88e588147000c1c780db013a0f2c00b801d005a021c1c790af0cf6124411a8d651cb2028c73640db8796000c00e802d01b642bc33d821e81b70e3c04ece67079a3962001c003013a19ec06d409d802e007401683cb010e0e3c0328101013a172400e8e0303be38dc045d08b1fdd000e00b801d005a0f2c04385c9071e022c03290af0202027470181df1c6e000c0ec408b811619e406dc01d0b920e441c780ed079a215406d81df05de3fbc71440ed8b92007402d81df03e638cc8598e94811700b41e5801d0d0242bc11a808a81b737ac0f98e8281170f2c2e4838f013a036c00b801d005a021c080849101da077c0f9808b1c5242cc74140ed9c0a11ac6bc408b83be07cc045821b043235ba045c5c9003a00b41c8838f117e0edc1cc88c7118605740458fef0db6388206dc017003a0f2c0168087071e19fc75c8e031dc642bc248821b046a35b4051c435117d02761e881f71bd501960328eb307a23b6a032c3d7079a3ae2016c02d013a01940fa80a280cb0e3c1c8802d0b86172404e80650e96007400b889f01b60f4c0f48e2c81b70e3c0f48e28814701940168391071e3d846f8409d80ca00b41c8838f0083010472c4065805a0fa41ee838f072201943a5801d002e39540f481f51c4e402c6f34065a3de0f741f983e91d59013e2ca855c805b00b40278065025a19ec8164065805a0e441c7804f0b86005c04e867b00ca43040e286db19c633d405183cf03e63412051c1f31a0d02761c8838f01da0f3c1ed8d2480cb00a4016806501e6013c2e485c30722007400b838f072a19ec8608707038a152467184fd01461b547f78cf503c23392032c6a101f900b60278029072200b403289a300de263c910898f07220e3c6c78679076e03b2032c029005a26741c8838f00ca013c06d809d079e0f6c692867b0cf2349c69486fb0e2634ac3668d2c81b700a4016899d07220e3c032804f025a19ec33c8d491a961b343898d4e813b0e441c78d1f07ce34d433d86791a6e34e437d87131a761b3469e402d805a3d1c1c8838f00ca1cac398895100de24f42869220805b0e441c78065005a252439789ab013a143407f409d87220e3c03283751a1500b602785cf0b92170c2e9809d025a342c06d8491005a22ac13b88d081b704b41c78d23072a03dc1c086db0af2133204ec5c9072200741c7850d1326057417b8fef124a33d467282df0396241c04e88ec809f013c06d412d87220e3c8f840ff80de264a07ec38f072a15da07bc985073225d2079c12d131e142c4c0406f8b2a01ba078c395128614342d2893d002a3eea076cd1f07ce34d206fc393072a164c2ae40db87220e3c06d8d231a660f346a040db87220e3c06d83d907ca3aaa06dc391071e3acc1e98ec681b30e441c786310a6a021420e40c58a4a3eea051c391072a454a027c04f07220e3c0518d1f07aa3482051c3e1079e34c2027c3e9009d0276199821c80df0e441ca90a680c7021420d40598de6164478f404f87220e3c1f783dd1d5100b600b8f8d0cb62ee4685804f19d200b41288cfb223a01640f38d1680b30e3c69182a70b6235342698cd91a9212d44c2404f872234cc32d81b903e6370468b81d91fde0b2c16386db202a353c66d85031a92138c4c9404187a6398201cc0c50cf608d2016c1b30bb23e3400b889e80570cdc1ab40298ae600362c985aa801741a468640058a5e134a001cd871ada39ac8248081000620dc0df8e0303e63a640b780331b69000e189820b031a46c40ba8e0303e63a62000c005001a000c6318c43000208046534001801a00140008c430006318c27b861500dd000e0058005001a3294000880b051a13dc2fc90090006153c2ac82a7048e32bc2688c01021212cc0148ca70bba215c30c861b0c2e32342ab802d196100a6005800110160a9c2fc82470a9e156426884ef0c5613da006c00d0002202c01486a9005500a6000800b005217e4123854f0ab21344277802b891a0422014c001001a10242059138801b000418a85f920120c84226823a801700044058315063e) (ReplayFast.packedGroup 6 0x947a38942804b04044819061133a04044818ed3130215a409e83691e261524785891f0692009445382b121f209ec0d240258202240c78985491e16247c00b8025004600747e3896d05ea04dc0a685cf0b86432407f865f05c2367209ec13d133a05e63499078827b04044818369027a0dcc7d682b1029a0e441c7859906ce43140ce80d904b60bd44ae816d0da605c40d7413d83060dbc0808903004a007400b8023059225b409e8535026e1a4c0a6838f09a6260417a8d991b2d04f60a6895d027a0bd46cf413d80060e3c09e817913020e6474441838d26040448181ad0a6a3b4c09b8183130106b610b869312ba0ad400181011206170c1c88017071e002c0bd817703590ad60808903067625740018101120605341c8838f001605ec0bb82b51b260a0487c42cb892a1a1210bc217059304047e38902842f005c0128023003a25b4318895d00060e3c2978631130225741cc8e5c820304044ce820113021a542b48217064e0534012801d002e008c16485070a4a263c24e904d09760dcc3fc87f30e8e21a411d829d0f0625b40dc864101fe02cc11a42c984b6085a163c6f322b1085e10b8201827214bc1004217914e0da4080899d05620b8c10b42b180463eb40d5c5990355085e4c08101133a1a542b4814d1dce0bfc13d81308203040412d8f330b9e17242e185d3042e43f4156c6592059085e00b8023042e02fc155c657205904060808597131e0d147798981093a16644d186ef0b023ccc82e814d0722141c29a817912ba0edc15389711dee02d446688a704f20b8c72542a787220e3c21183990ace12e463780e480670e441ca85250b2e00ca128c57f068a40b43868250854b0d0c32c870885470d0c79c429f837609d46e440f18af603c212dc00300c62572128c659219d091e2bf8023219d06be0d78d9a817b0e4c1c7865b017908ee1c9838f0afa124410fc0b508b1084e1c783950af247e2100c38f072a46820e1c345032906b60e182b283430d9c841414d83423d1c4a1814d0a0e04742e185d3071e149429a852f131e25744c0849d035a0bbc82e820f133a25c42b483990402240c35586951d0e12dc1b987f310d21c6a100c52f130214d44ae820f12e20e6482e899d0b9e170c1c790bf2192152407f865f06c23eb476041ad829a14bc4c0853512ba14944c781a11e8e250c08e85c30ba6247c100890320ba267435581ad073225c4107c57d20b106b634a852f07220e3c0d68eaf02e61b5c6d884e31d85080617a814d0a5e260429a895d03423d1c4a1811d0b9e170c1c790f920ba3f1c864899d12e2197c46683990c863a120d7d20907be0fac73f41a1823a05347a388a7034206bc146817b0b92170c00e801720ba267429a82ef0dbe1b5c4ae90c5038a3fbc03b8fad225506be17a89028343053400e80170a6a021c08e817d02ae053429789810a6a2574292898f114e3d1c4a1811d07220e3c48f905d034212041db899d035a3aa44818fc7093106b62e185d3071e0a3416e86950d563a1a0d0c11d20ba053429789810a6a25747a389430b860e442e98399096a25c47e389030d560b7468d83d31d21053608e905d000625741c7839520722674001895d023a170c2e98023130215a40a681030302229c0ab891f03421a4c3558ebf128643e413d8349217e15240d28fad035700c40d3c36721d10696195900e83430474001895d0306484c4a14183829a06040ab800312ba040c453838f21f209ec0aed21f1c990536001895d029a018c453414d85ee250c177891f06920bd448182db000625741c8838f04f618c420e816f02623f647d64131865e3c8c80b412d8b2e475a081c085030d0406378857f1e3d03fe4ce8643119903f62c2847b088102f62be80bd08bd03ce356858704a5002600485a880a3000c49680f3092a0142079c57f12921bb42be89310af224dc0148943000624b42af854907220e5444884890b0a108c8eb893d0a12127407985a9103e32f440840f3803a008c39589510e4e03547b8405180060144496406387220e3c24a806281e30e4c1c7906c81bf15c437880de80b315cc02c40e992f240ac46b40db8d561ba2051c42323f9000e7a38002805b0d643ac40038146000c1c7802d12861434287893d20fa24da016c02d0146036c051802d01d20e441ca803281d3163c06dc3b7127900ce0ac84fe805b00b401980db01e60e02016c01d005a036c01980a300060f2c00b8087092e03c2019c033071e0e447568c730b92170c00e80171caa03a46f3889f03d6389a074c38f072207dc72a40338722000c1f38c930b92170c00e801700663a3c73181f303ce37cc44f8e2e8067000c1f380db005a0f2c1c8801d002e021c73183910202040c01940db80060e4407480db079e0f9c1f08ec881d3028c001802d0796007400b80871ece3d1c07840339b0a0e446b485c3002e05bc6d980331be641240e240a380060e441c780a301fa03cc07440fd81ee03fc07e40f3879600b400e8175002e05bc043800307220e3c36d86d5092e134c28180f281ff0f9c1e7839101ee0dd473140fd87220e3c07e83db06ea395207ec3751cb503de1c780fc81d303a407b836f041d03f607e83cf07b63af207ec391071e3ac41f38ed081ef0e441c7922281db15cc2d540e980060e441b980e906ea392a074c38f079e0dd472440a38006)) (q (ReplayFast.packedGroup 6 0x15242d48f0b103e450c44540658006068c100889d1e8e016401988a3093a428c0d58561115e03c480b904d10c6047443882531b7e1ab4445835f05de3c2c0ab854905a60c440c840179f8e03fa001c01701b2000a028d02520b9000e7a3892d000614940328533004a06ac2978937127a25442838051002e11fc15a8f5d0d62207c487887121163ba406788da80df033c84540659e8e24b400180070a660092028cf4700ca0144496406581b2005a028cf47002e080449b83cb0006141c2998025000e0ac42b0823b205a15fc1a2905d1e661c2c49880650c82047404c8693090a10ec26080298fe61f6200bcf47002e014449680030a6600a4012405180a214c401240519e8e00a6003806e802f3d1c1c7839500b2254400b80030052014449680251e2640e42c3810111ee24dc0198561127a142424e85a910421fc443290171292037e82e811d00ef05e425d40179e8e22441c880170066037c8458535125a04a488a80771a7d0ad62c586ef093a15842d4881f10e21fec38e871909ca0c0c23040df9e8e243c49e858b1b7e21d443d88650fee141c7a3801d01be009408085a90aca158c2b082f91291037e7a390650a52037c47b8937202e2522080cf470201087e4388ee881ef11dc10f80f685071904816421d8b2e0b1a10dcd81237239e20fdc0b3046107ce24a90ee838b1cac81541afa256078c0fe8e40835b08140fd8cee81d3217407481f303ee077c71140e981d207848b141ab8b0e160c4cb417180b633e46844143862a0dfa096c1f503be07dc67e410d9b7637240f48ce081d338440f28e4e8017002c01280bd8a6600a2005cf47017a001c005806f80de0ac2005c2010066002c4b38661000e03a40a180bd1e8e04340d189371e8e050c07485870016071449e85090b5104362c38391071e0e5444c80f11122158c1a6871f10f61fdc2d485070006225481c812d214502f600385cf0b9219cc06785c90b9e001c33980bd02e20432032c065125905c600e8363056a422c0cc854922ee05a41898190828702f400580070b9e17240a1867301ee033c0d540f788f603da0a1c00b01ff120c23d889881ef11fc4a940e9800e03a47a3895081d302f400385cf0b92068c457867306c6033c0cc810d02e202140018962817b1614003800b028606bc4a880ff0cee06b405e867901ee208443281a3115e40b486480e881ef11dc00385a9034603dc457849512c5050e0198587035e03fc0058677035a02f423b81c50b52050c0d18ed3214612547094143927a14240a18936838b1bbc330881f104221c43f0871f0e320c0c1a68931127a108c270846c835f03fc19981ae835b40b40d641af800e173c2e483570ce504f66ee8e0b03d6371a07fc0bd0cee002c07f8f47205a001c4a885870dde23dc49884770b86174c1c781ad129208043558937202e1a544368eef1d8a334c3fb842d0b5212ac3d640ff8016001c07f813d12f2001c48589ab0b860e442e9838f034622bc24a82010066258c3558989132e0e6434a83b71d5d04f600580ff035a02f433c84770cc2161c1a6871f034621d443d88650fee16a407b8201035e1254444889d202e22aa07fc677205902f633b8007017a40b415840f191221cbc45740bd800e03fa005c0070b9e17242e18391003a005c1c780bd01e2124433c848d0cee19cc10d902d056204f44558087001609dc0e288d08437001c37c872b056204f445785c30722007400b838f010e002c13b88d7038b0cd4105821d038a08ca09ec95f0e56258a078c00701e202f415880ff8b9e17240158672817b04f41c9838f01fe15f405e828308b239a476f81f7216a016a05ec0ff017a08ec09e80070cc2173c2e4848d0cee19cc816802b06c6086c4558891115e15942c2834d0e3e21c444a881f01ee16a210dc5c30722005c0d188bb1f8e420c0e381291cca3b5410d8df4827b0e4c1c78477027a0a0a163c0cf1bf50ad6067819e827b11dc10f847701e2001c7a3813d05630ac44d5873112a10ac6397872b129104f623b80f10c82196c7a382b5027a15941588702856b3d1c003886310e20ad424188ae856b19842c3871f069a0402158c32b066222ea10fc393071e087a02cc059056103a607489aa843f15f410f42b1800e009212dc0cf1ee106be47c895f202e255a094c93d076e24b2011c6d32189001e003802281ff0e4c1c786790cea0a0a037c345055a06ba00ac391071e108c1cc8c711021001e07f85d7072208ec06c820100de384c2cc83670e6e363c862921d1ee206b433086ad028a030415a825b0e620ac4767801502521b3c0b8816d000d0ad60d682b50e62264c1db895e856b384c158858508fe0edc2d4896b103e108c7f442b18b0a254c4ac847b09d2207c2d4400787220e3c12d87311d623b647498ed11a7e36841f58293000d096e4ba8993130a11ec211908680df149403742478fb6208a10bc3b708d9084e398871a835f1c3412341ab810a043207fc1ab01fd050e0a18212835715e416340ff9e8e0d9c2cc8937033a43143568d8f0cc20d9c132893d0046161407f81451e360364400892d1ee21d141db80c108e5008e01181aa835b15942b189748307383c73d81df1c8d053636b90c481ff0e441c7847701fe120c23f88950c6214d420c413d890622aa07fc23b01fd0406241889081ff358423d8930804b) (ReplayFast.packedGroup 6 0x8613a8020814302f40d881b301423f348ad801b028641e481686db0cf604340b885a706e624fa050c01b048602f401082750142006c1218143036606dc0d8893f055e23cc0dd81b503ce07a40f5844d027a33aa0dac1b3036233740ff8203089a370c09ec6df0c6210d46e04021828622dc01088c904de1cbc458836511a50286814801b8286006a01bc1b3036237940ef8e248037006c01b813d017a0284010827704ba223209ec01b04ea0dd401040a186ca0e6a01bc01b036a06c401b827b04ea09bc45881fb110500de46c81b5003609c444681b104d207ec45b401b806e06cc0d8813d048203a405e839b0d86363c1b382650c6219e400d80a1021a05a47ec401b8b96006c7a5893f125224e423f8e5e827b00dc0f0813d1fb202f41cd41e182d600da09ec1b3036205d48ad4037836606c401b81e1017a0e6c36190c5027a05bc36a8fcc827b06cc0d880e90d9a0acc1c98dc9027a364a0f0c0bd006e3f641cd41838db6376209ec1b10566060c14a813c830706cc70c81e11ca104f605e88f3120a1cc447f4037836606c46ca8ddd027a09048ad86db0daa1b7c0c18e7d1ce20a5425985e70d121a5c427874102de36b40898036898f0d4c78340a185c20284398892083ef26640fb88fe855f0bd415744c58c863ebc81541af835e44ac6e381f11c150e6e1cd899e8987159477f9016871f164c1c790e8880f164c24785ac87370e6c4a6872b128904360d981b1021a113420344b58e5e2892255c6830c6a1a12252c3f70995120608984fb104d00e601c819c85131af414482d288d7003c7ac44698c864622229c595093e114c83e445b868a1c2217ec19b0332152417e445982260af40a544499016116a1c8c34f08b10b6628482d883ef0cfc0fb43358b2e0cd217cc39105f10246224809088c30d3c78740dd869e037222cc26f2219115e2c587b085930cf4164433186624352222c3531e0510ce17791a884bf1a8418240699fae01a47b84231a20e41ca010c02108660d047a381b5036208c4059825f11b2220c0d180bd11cd097e0da91f303660d8c793825f186e19d40f58cc8804310cc0d88021036a07ea121c3430889086e05b8de8804308f42e885cb0366006c010834104860354339821b1b1608fc72241fb868207ea219c143116e10cc137887f04ba22c20fbc1b70362410209ec1b3027a07dc70e81e51ce907de0ef81f71c8111360d981b1021a077c0fa8cf2888f0b7413f91b6888b19648f94365836606d41b244359266143c4944393872623cc17088f0886709ec13b88b6870b0bbc26b436586ca0e12217c72b1b7d10b643e826f0f763dda207c51d0b5d084e2b2821284bb06cc0da836304b90fee2c3871e87371cc439789a684871bcc1b38f26838715fc0e14241836606c46ee839b1ca5050e1ac81428437198410d8243048235f20a1c14307f5060e0d981b103050976067825c827b06cc0d8813c881307b46dc44079a06078c70843fb866e3c9a1e1c26b07290e86299800c873f05147cd4395843e3dda1c9c2df05c624321c8c6f1068a3c9a1c7c5910e4d0e16338825e870708047b8437f8dda15a43d5437d86c63e921bdc363019e06620d3c599034d0c6e1b1831a86f309ac7bb43718b1e16aa1b7c01d20550d8600e901686af06fc889433b833e451c0b24335894a0584280433385ea0602190c5931031087e10f87b4863f1654391431b8b263e94001819c810715cc7f8407f810601fc0134301811a011400142ff833e0bf6187819285f315c42c9834503222bfc8498fa5033a023400142f386861cec32e8f450c9e018a172c6350c32018a16cc49d0b06139a048c637012210a2001c0030fa50b4600192068593000c68c42b1800617c2153c0032205094e001869a848b000c8be423b800635da112c003234d075e00181d68403000c88041d980063c420d5c0030cd1059600190cc8267000c865412980060bf2093c0030c990406001866a81ff000c0b240f780061922078c0030c9503660018132814f000c053408b8006049a034c00300d101960018f9280c7000c2ec40278006009a02cc5950d821c8a02ac0670a5e25f42de8504806715a4826402580860eb200ec21f10c5005e02a83dd1e4100060008c1e802b06ec112400b800602bc433400782de1b9a001c0bd004a080400b823b00063d1c1c8838f000e1614019800b0b4a0ac439780d920ba265c4c4897912c6047424e8399076e31c4153400b800e00cc00b8585040208ec4b3800b0b92007400a899712d611ec02c85a9103e21c477488e5019e022c13040158066005c100801500b3141c0318e12802b080400b823b12ce001c2c280650b52208440f8059131225e400a80d912c5005624e8391071e0e641db8c6f0029016602c80170b0a080411d896700060e441c786ef04a636fc35680f11232245406c849d084624443d58399076e31ba078c5c9003a0bbc8458157019e076416a406581b203da02cc01710f61fdc06c8033002e1614100823b12ce03dc70985a8802f000c0d182011e8e016444e80f1006615840d590a31146127400b888900ca22ac1a2905d023a040443a887b0fe21fdc25d85a90d26091407f4101868a15fc02c8033114622bc6df888b21160ab4816865721e1005e00181a31e8e016401988a30402428c0d5889d0ac222bc0788f13002e))))) (q (q (q (ReplayFast.packedGroup 6 0x244a277c387104a25da272d05d0256047484980bd070e0e341c4897f097245fc29487ef134224743fd858b0d62139216cc0bd09ea25fc2b3896e856302f416c855f0a6e14f48ed8f130562266a16cc0bd070e0e341c48501023a04d409582d91336260c274852909723dc449187ef13521fec35891d485b314040958135023a0e1c1c686ed09f612e43f787f50ff21fec3ed874705b202cc0528099017a13a40d587c10aae13bc29c896e85b304dc0958135023a02f416c89010a5215bc34a891d02d6111c1c0894085b304ac09a838905b205142b7c4e905f913ee05e897f09d214a47b8891709f6261c35882428a0302f41c683890a0225fc4c189650b0615bc7ff818d006e24d41a081450e6223042738803205515be05780a50a56155a280c0bd0a02266c4b78559015e029429c852b1281156605e8387071a41240c6890106821a544658555896e3dfc8174539817a0e1c1c58099015e029405981ab11960dec32188e9087e434c8374501870e14e42ac8973128e15bc04c80af014a06ac1bd8fd911d626a428085548adf0e241c5818f031a00dc2a4830f028a067c060847b210d15662c1838d0712155c824818d068215643fe84e7028a00da2adc7310a2515661c3838d0fe2219425b869511f623d445a87312055155e3768583013202bc05280b303560dec7ec8557125e25dc45e88dd0e62090c104866704d61ac426391c91225155e1c38541117222cc46a87310aab209473b8ee88a830e1c1c58643087e1f6c435902b038a1cc44a745399ffe02bc052852b8356138227ac5610ac62592277c387071622e427a892e856302f44bf82b112010bae2be82eb016a083c17fd1b30256064c18784e903320bfc0aa84ef035513a606584e88a53422c18184e9818e009a175c2ab05d60fd609c8ef3236614a2175c2eb0b0614e41fa889b1f8e221c28987311e8e223a1fac2eb0afa0fd477b91b31182068c49a8f291e7604ac05681ab1fb214744c384fb1f22237a1fac2eb0b0614e42b285830afa0e1c1c6838907163f1c8d981a307ea14ac47a43f58aca160c26c8387071a0e24197851305621a542d384b70fe621a4382864107ea32b465c8c991906113c22190fb09d22f6c0738bc087eb0e1c1c485410a6a328c64783f518ed15061c383891e1231dc637854101f230922a0c3870dba1b6463d81ef18b914e64c188a90a7214ee0d189468a7346cc2b0857d070e0e341c4838b0a573ca479d811d015a12e40d584830fde1f043f080c108dd0bae05e899b017a0bac7e391b31202144c4bf81391de614a68398311015a04bc0d58027061e14bc290c69d033114761b181430331144e2b4844c85d702f4175858b08e90bae05e857d05d6250419bc72d08e90ac63768387071a0e2c2b4869505610bae05e8387071a0e2419b82a11e260bac0c8897f1202247408e832f0d2a09fc15787ef0ff21fec3a384e709ca0af414d40e5870e0e341c5856101c9076605681d9034d14160d58fd882bf0c0c1af85790332067c0af8553001608ec2784303819608a2121c583071a0e248ea82430e860c0c83145018e621cbc4d44247848e16a227ec3590041091e123843889f7260c395898689ef22a439588ac89eb190c21f44bd897a3dc223ac475134113c6053900089df154c11d44bd819612f20efc33706b2077a1cdc39b10e913a603392050a0913861ac80211e51135e3f8902488eb363c33090c50d5a0e341c4838b0b12139440087451ede11d2265c387071a0e2c26544d58412411a268c1450182421a266c38d07120e2c2c4846d210a1392121c38d0712090a265c567087200a425c43018602204a260c387071615ac7fd902a81db163c07644bd818e029c107446ba142113419e88fc886b1bbc1c6838b0869079e1a08f510156064405c81e6889b0e1c1c690170d2a3e0212cc6ad09c9090e121825881cb039425c43ad88d60eb221acee90b1a390a203c86b0fb610fa1cdc7f109710e4e2b784068707164c2b985ac86cb13943fd87ee8677190422d431ba0be25a2180c74508d90bce1c4838b08fa11ba172d02912690b462f48438859325dc86388ac8563383440a42af897a14e426042a793fe09c4558425d9d3e35540f68e408467082c188828704663c94023802684a7082c8c94245869e072c138824884870e2c1c687aa8483199c770423b80163ea404b42258256002a100c593036206720ffc34523c907ee13f902680d3203442c401b803601a20fbc01b060101fe00d807e83d7006c17241e980360bca0f3c01b0635078600d838283bf006c19d400b8036002a001c01b0005076600d82d083af006c16441b780360ac20dac01b054d06ce00d82528363006c12241ab803608ea0b8c01b0449059600d81d68287006c100413d80360762099c01b0355049e00d8164821b006c09941018036049a07fc01b020103de00d80fe81e3006c07b40d9803603c2053c01b01b1028600d80a680c7006c03140278036009a01bc18d031e0c3c010c5490339006e00d905d003602f41218143004224fc45b80a1036606dc0d8817502ee05a415788f30376043413488d91f460e4c01b85a51bc104360d882410b4a3742010c01b017a028412186f90ba2172c2e285d5036200840868241027a05dc1b98dc91c9a16940fb81bb21f904f682e801a821b006c050817520b9) (q (ReplayFast.packedGroup 6 0x1b406a808d0326152c1238fba84a31cac2c38503048f1ab438e887510ca405c44381a311e90906046817f0d3a00f4013421d8346039444d4195826a04ac2744059805a1cac1c585a31e8e24d41a681a31136087484480c10482237a028c643098100b60ca802d04a2014402c80e50e56161c8689083061e3bcc18d8565070e0e2c49a851311ea41247e3809905d6091c497431ba1060c3c77981a31136144c199888685d7223c244892e81cb039417542f386823daa175c1592106422401b8317061e032c0c891d90015039609a812b09d2422202cc72b0e2203944b4805911fa144c4bd856505423d3c179907280b31c442c3872b01ca25a4769897b0aca0e1c1c5831b08f616a441087d70fe210e402c82ea8637159449d81a31142412486482f38132150446240e59f8e23f428983f512f5014602880e520ba3d1c4a340e5832a0144016825105e6161c3778387023a04e409a831b128e24d41a2907901ca14941558f9718ed0c6e0ca805121a20bca180c2f708d50bce7a3893a80a300b4128872f032a068c1798991114240a418d897b08f60142179c1592106422418b830f06c63bcc180813502560bcc27488848603417401b8191115202bc2a5811b09d10bce1c3838d023a04d409584e9113615841cd8ee884a300b40ca80bd131a11d44a082f321120c044cd8f33011a0942180c0bd12820bcc452908306c623a4139830f1de625fc0b3891d0e5a4714199890085e702f425b899b0e5a0c044b784e505e604a42ac907312fd04a605e8099016604a427042f3817a04dc09c82f2896f02f41c3838d07164174799902920be047404c897f12de0b6425c87f50fb6132a23ac0bd032a43444c643c386561cb41e1446b81e214943629150889b02f416e84f685d70e1c1c68569097104a632188ca80b3026481b402d832a016401681290342358449d41298252077e0d08990825302f40ef82eb02510c0605e90c71f8e0bce4bf851312010bae376838d07120e2c2b2873105d63f648628d8f079219842c2847b193e0c02175c7310aca06844b488a1097a11ac4bd41df817a068c094c1a1131900b60ca8059135226540948977005a22b405e89a11e8e084a016c0bd13421594179894f017a26841c3838d0b2e0d6401681df033a451c060898702c2002c23d82eb1ffe135c3f142f3817a26842b2873105e6261c226833792120cce0ac8525026e0cca179c167124e0874477832b017a2684398903b232a242446a82dd05e340ac1358f148253065402c89a9085604a41648129017a268415082138346253a094c98702521a547e389088253261c05e89a10aca0e1c1c684b70fe621a41098f47129d0166178902d00b2195c4bb405985e20164155896880b30d146fc9079205a15fc02c870d211d01462b18387071601448dd843880a30e1c1c687d90fe6014202cc6990bde0e1c1c4805903d604a433a8eab1c4e3ab43d381ef1cfd0bc621580bd070e0e341c5902d205241e4078864105b21a4c17984b70fea1f6c21b847b131a0bc44d042f392f6261c178c66d00b10bae1c4838b048716142374195817a0bac12182f1066e22940ca902905b1065605e896f071a0e240ca87e10ff6162417984e70182030c0a287cb11d106562bf838707161f543f78475032a132e141843e88eb02f41c3838d023a04e425c897e866f0bac1218475066e068c7a3892e88eb0bac121833705e2122482e811d1e66026426581a31fba0b9219bc2f1112e11ec82e811d0272226c8dd84ca85e313f4272833705e211d42c184cd111e225c398847b070e0e2c2d484411042134444044cd8b0613941c3838b034624bc24484cd0b52110441088b909a31f5c1a09057087113363958537129e1ab46c78661099911d6178833709fa139437680bd070e0e341c588a512de250423a88cb0c86026c13c843f0fbe1f6c3bf8331061216244094475868202f40c8854908ea02f439684d109ef3c2c48e44e1870e0e2c20391ae832b02f404c809b032a0d0446544d18b160e341c486b10ffe36fa178c33709fa139405e838707163ffc04c84d1114a25bc178847d08710bc605e82a112fe0e1c1c687d90fe612dc349869505e22402268c3371ffe026415084fd09ca0e1c1c585830a02134444b847b08721f5c6b0882109ee16a2268c4831e5215241c4838b09c20d64268819e8a03160c04c8387071a0e241c5889b12ca122421c87d50ff6139c0a284e0866f13f47a38137027202f4280897f1202250419b85128a0304e409b8501023a139429c889b034624d229cc583070e0e341c484b90fde1fc43fd882123aa1ab429b844d0b52122444345378e621cac862894e8a0302f44b7892f12ca156c47d44fd817a0e1c1c68389115225cc4cd84890b06158c280811d0272260c25c84cb0fde026404d87fb119e139c1a081450346064c27e89468a0302f44cd85011ffe14ea280c0bd1336158c2c18489070e0e341c4838b013210e43ea87fb09ce05140d184e1128d090e12184fb9de641cc277c311061e0ac605780a50561139605e85650ad625ba158c12f09d206ac0cc424385d60ac4799905d2126029409582d909ca13bc8bf84e90a5206ac4c387c1122e1bbc49a86b10e5e090a277d05d023a0e1c1c6838909721fbc3fa87fb0fb6475482e812b1e660264849838722fe14a427786b1104a) (ReplayFast.packedGroup 6 0x43844d0402d823a02f400d812912fe02ec799899b0ad200b41cd8137120100b605e801b1e8e250405d8f33133604a44bf802d0a0e1cb405889a1131a3f64862850b026605a40b583c912b618b48b385f5083902ee05e801b01763d1c4a040bb817a006c05d818b023a04a44bf8387071a3c4c48081df1e162474106899b0ad21a5425f900d088d083605d811d013204a410641df817a006c05d818b1e26240408e8099025225fc2cc89a103be08344cd417982f2111a106c0bd003625fc1c3838d071641e481686930c82195c4b782d9087e00a425f41df8ad21cb41cd40bb817a006c016850703be25bc2be80bb015a0644188830f035645040f041df803602f482e899b013204a44bf802d0a0e077c2a5854903a2232c05c80ab035600840cd8317023609020e8c569017a0e1c1c58643087e1f7c3ed877f10d640ac817869512023afc4a0906f0e5a07420efc01b017a41744cd8569070e0e2c0c890bf0682240446586950c86101c8174129817a006c1c3838b0af240a44cd81391e5225040ef88a5232a063c10788cb013225bc2728643025210fc39687df13421dfc12d906f11d1077e05e801b0af204e479489412052266c0168507031e064404c8311061e0d0409781df119607844b784e5096d07868d980ad03b206ac29041df81ae02f439689a1006245d20e8c9a1006223a2058c0bd0e5a06844d040518c620b2a00dc02d0036014405881d103be068c7ee825083bf00b400d80510162074482e812b21263ccc844808d004e01b40ef41d1930614244c890d10a7502c6028801b005a02c44c188a90a1203944c840b180a200b428381d120ba3ccc0f082eb04a2089417b807b0162077a0f0c1d103c20c0444741e18afe3c4c799905d00a200b4283838707123dec82f8225211e01ec0ad818505ee35cc17288f51172143c0dd892b077a379a0e8c1d100a200b40f08213043a226c287820d11250876799905d044a0efc078421385d64174799822500e2417c84784f51e6602643978587070e168c1bd8c890dde0e1c1c6838b102210d43ea843911b9078602881df00590746028801b005a07440f089870a1e14244b0899503be08361dd80f083c300b400d805122fe07420efd02d070e0e2479983b30b4a3ac20ecc0ad0176009a0e8c9a9130614240ef4059a18e3f647b8815520e646cc0f08fa080a3006c81482a11de641cc4a38311061e068c15888a8809321d43eb91bb1049006e02c802d003607440ec81a3041a01240288509086e02d40d088ac841b07640d18369005a01640e8801b09523bcc8398213074a0c5422990c7086e143417f41d9805a016400d831b054241cc109892f2366431c0ec41d1803616942b2820d05423bcc09c83250e021a4c18281d1125e24ec296850d1255074610681390a0e15942d28ef3064a1c0434984d3060a12a400d81a3074a431c29683a903a22282109c2130591083600d85a50636068c0248fc700a2405c10e890880a302d444d404992ee25940d0850912d1006e2d185a50b3a15943768387071a0e2c215805105f6190425e835b009220443ea8439013241cc82481090472006c284901711fa22d41328341223501261ad859d0b4a168c25e856505f61904028842b08ea12e419b85a5041a012405585048973230446a85090342231223acf4f054211d40d188b886b716742d285a30aca1bb41c3838d07160d6c04c84390faa12e44084337930e142480b833713290d6e2ce85a50b4612f42b2805120e6412411c801b043b142480b81a111f9006e83988c106820d6c0c68935026a08740d182eb06ce006a25ec56505f61904028842b0dda0e1c1c6838b10c621ac40887db0872026483990490472083464444b9870e3222106d0730212083211cc987121212e446a420da09208e410644b9868240d41cd42398a120d9c84188fd02661a542fa8cd2841b41cc460834104723f640c6820d026a06aa25bc64309c112860248f9687370e1c1c68695202e3dfc25f431b8636068418d850712ee253c4c3857d23663cf42878f29015a2584095807f05ee419c013431b84a235844ca8509130d0746286813312c1016601680590636074428685090e56168c7a3839b03460e94028847512aa0bac46080b3010a125408744759e9e3bcc83984ef11010e964b284fb112d0e6e49a892f1e9e014445c41d18636143428480b505fe068c0e88f3d1e1a04e449a41d18636143428480b505fe068c05680bb0afa141c0d581d112aa094479482f7025601fc0c241d185423bcc09c892b061e44fc0e842ff85d6224c1d28ef3236641cc81c830f015a15442509147004d02d610780b50afa0bfa18dc72b063625a421b8475114202d41cd4475834624ec1508fc712f6405c47e44378aca0e1c1c688690fe60e6c05d80b5015a22840d1893b05423f1c295897b11fa047434a84be873715f479e8f0d1276068c17f88a08637168c3958051118a0e6c18d886287371cac2d18051118a0d042b2838707160e6c21c80991dea06342bc897b202e04dc47e439b8e56168c02888c50faa0c6e438831b11423d1c0d1893a85f70e1c1c6838b086e1f6c43582fb0e050c6e6c48549058e3ba447142eb9142142444d42519276142449a405980b2091e779830f210501663958587005a141c02c90d102b2420c84480e5061e0d1c1b1833304a2))) (q (q (ReplayFast.packedGroup 6 0x448c0c291c30256009c0468f331dea152c27f8ff90dd202a435585ef1f39098e29281c9211205648a683351f7601b42a58027011a3bd2129c52502b2165c12982db2112059c82783330a4a091c0d08ef723b6098c5b48ab316aa2c745ae8aed0dda09fc34a9017039616142118ee710c638f461a827084c70b6c199852521060c641238ef70682059c13182650da2464c7dd85ef09461aaa132d1db04ca0a2c13f81d3152d09965a98aa904ca2d32145c28b03a62ac2145c4890b0e1bbc0e98aab08461a54261901719a63b9c4318271895a2042132c271238d098e57181d31511094e15282a30da241420c0c185030200fc88a420d803e3f7405fc0bd017d05761b182f8817f007c1068b5f0556007c8308b0520522e4c82e812b068a424c79986f10092423c1298acd06c607dc0b2851d14f602fc59a816b02da09e404782dd06461a340ae4253971245fc5cf857f214a0a8c53d42398686196412982a4841b007c02481a3068a1c3400f834522fe2d8c82e812b20c23ccc2bf86f100922d3c1068aad03ee0d8c0b290f3011e08ce191868d20f1083685282a314b5080641087d7050642020f0c0b9004d007e00f804903c23d1c13d827714b507867a381f70092007c13d81e083ef0d8c1058341039200e428e81430356455c0cf4039829e04ac01c41e184e22ab200fc0bd1e8e007c5ce81f7009104060e59128803f02f400f4059873210e200fcf470202016400f804900622e7c396834d03c229ec8888b891f8e46cc582820102622e4c7799073062202b4097826484033f1c1718b0483c304f47a78b051726047e17181308203047c02c407f8a3a15440958de280b301fc00fc1e1159a016402481010e5a2e7c09986c3003e1bcc1b385991fb23dc488390e90b822e240a7904901260a2c87b8323068229ea080c049159a04045cf82011f2229ea100cef703a62e22080c049159a040453d8843003e2e22080c5991e162cd47b88fd91e9e04045c991c51609078608f805883930d048b6411f8346012203fc04916be120c100807f14b644445a791b31f8e2b9c100858506c6047c5ab84c30a1e2d142468ae706ae296a08fc52f1de604e48398311025e078203fc2010b0a04f47a78ae716ae0cbc2618695202e141c287886310d22d1443887e10f321e4408f8b1702ae0bbc84586a3030a0344095807e823f00c45b18ef7169e108c1068b450c623d3c5ab813d15ce082c1b183510e3a1c7c356866104c63cbc06081c908de047c16d86e6823f09fc160811f0535083e796901680b301245af8aad0466296c87b8b4f003e0524107401f8afa1bcc09981a70b323dc42e0801f012a016489a423396be012477b8b4f06822ab411c81d304662d8a11cc34104710a3e2be8f3d23663ca4056812b04cb06ac28e42518a8a1ea2127c205230d08e60a48233a18a1b0c37983670b323dc47ec90e90d72053c08080930d3d079e2b981e68037006c240422f8036214a08bc341022d08762b486950f05084e13682090661083e7c88b62841b199438c860908d905060a18140840300c40a441f783462d820efc27f1ed9074e7e887e71dd10526395873116c504fe2b883a0809302f402441178ae62bfc0c8804506be08040468fa48093286c0248f4713f63f647b88117143a41740fb8f32822f166478589ed006227347ec814f0aca1cc4195811713760824135820d13ba471416e8a131eee41cc02c87b70132282c3bb864320dd045e2cc8f0b13da00c47ec8f7106ce0d047a78a130202277434a827f05ba3b9c08e91070319040609f9049011a06aa024ca1b143e01244e68f4713f60d8c0808a1d0de24174849834502ca04ac28e81ab04220c8c08b9078820304044dd85870e5e05244ee836303a627b410781df1425083e77990730a5e04e41888099025e07845058643205636dc84041df85ba0d3413a813083a70d8c0ab82ef03a6284c29781390d45074e19590170d2a218c43488710f22406c35682d304fa06ec171829882933b4c8248fc714260264505847b084611a422084af1b4904061b1834d0e5e161c1058ef71e9e04f45058a1313ba11ec21190170d2a130c43188690a1e21c43f087990f22406c38f86ad0cc2199479782630392030406980d108de04044f6827f05ba111c160811f823e0522080c36302ae0bbc14481d305a6040411940499436287c2c383531e8e27ec3978049143a159419581df13760824135820d13ba083c4f691c504fe0b745098f77034a41cc09c87b701321ddc5fa82950441083e84580c120fd08368248fc70132131450541df8e5e3d3c50981df06c227720efcef714160d4c09f8f132092152405581ab033603040e8c66708f63baa024ca1f0e5e0d4c377905d1e66418408e89dd009226ec104826b064e026481690790c8208bc62c8ddd0d260a3a024d0291426158483089dd20ba047439783530b0e3bdc5058ee90cce11ec211804910ea21ec770878f0fee03042d4908b095e111c4f6418ba0ba04ac79990930a3a02b40d5412980160b32058c61d016102ee060908881633d2c1e4806d08a1018e36286bb00c500b6432902e803702f400d812912fe02ec799899b0ad23d1c4a0832b005a063c786818d0a9225bc1878341067a067c46589010182190c0e88695089a1c1404d8863114a1e0416388e9069609ac1e18209049e) (ReplayFast.packedGroup 6 0x131c43c80c10f0e422c12581cb13a913fe7898549067a412417a9107062f0c5c8c544fd855607fc84440b98e5e1cc458740ab826e412485f80b9015615240d5819b233205f2224ca191b7e27aa10dcfc722f2412205bc491016e196c224821a82331bcc1b38d8f218a3dc408c8fd889ef12548b844f5892a47da278c51b216d13be24891cc89cb07042df903d1aae19f20a8c1512349088e37f822283c7078c6768e0903e2371210ac2b109c9046e188811a83cb3d345404119842a04620f1c1e303ca07f467f41e39c7e078c6a942b189de0ac421a44ef87c20fb41f78d2489cb2bbc6a044e1809a0eba26bc5ef0b9a197a066cf7b019906de0d5854b0a9206740cd8317019613a40db811a89a3199c14e40cda0c2033221fc1b520b907561358209087d03367a380cd03aa2972066c0cd09a1134e780838889a33d1c0ea8ae888af0cb41048456895b0bbc89b40cd895a12d406644ad9e8e0752171cf4110350a7e171829e819b3d1c58c80cd095a40b482e8f330c82047404c9054895b12b455744cd95a6072c59e4079879601e2025c3450afe40cc025429da37a1f9c10b41d5853a03362bf834503223ccc07882250cde03340ea44cb8732372a262c3b716f90a7614e84b5095b12b455044c18f664602256ca330afe0d140c88f3320c240b408e80991522190482d429d896a0a7425644bd87123c048de44ad895a13048bf84bd1e660264816864120de199c3ba8781071113068308ada897b4184586429d896a45fc14e8a4f05ba09fc54186671f32039453d429d896a0a7222bc66708ad0a76193828d0afe0d140c88f3320f2047404c8693232e12dc14e44b9896e111a0bcc327167a15fc1a281911e66047404c8179096f082413587930ef60a0e1418226896b15fc1a29093032204ac29444ada0c22902255c2dd04de0d0a251c2dd06850cde785908b0b020cda059c0b309d215bc0aa8096893704d40c744818dde127472191bc88f30d34415447582b214940c2425784ae2c32234c74309d500a601482ae88cf108c226886288c30824135907e88a3190c228902a88a71fa43be4451a1ba21aa1a1c3431eed11362c4906a80b3159c211847900b1085e2c4842308f2085a14ec1bb05390d0e3da87810f320d0a21fcf330c8202648c644398016064a21bc423018611f42c49046886b3ad476d83e91a8510ae57d873115c510a67a0838882bf08440134127893a0de425d40a78606057c063812709e2029c18880af001606c47f2437986f21fd2203c14916c10cee349833b21010f0e2cc8367220a3dc21aec21106b90efe194832714890ece1d98a30877b207c410887110ca36fc4d8902b13e10ece8158ace875311ec00443a588f60e8635882b487370e6c530873115090e6e397872b14bd006e02e801a870f0e1c223401584ee00521c7c9b30e5e27021c6d20f13fd0d761ae8f8884c31ecc3ca41d583aa0982064c0c9019a009a1c5c86503890e261a781cb239d0e1e3c983798fb642021b6ca25205627021adc4990d05070e24181c2812f019404b424f85b6093a094c01302510d5e1b3838e85d711ec1754239a23a08e21a1c36708c10ad628482b4866f030426341d18906074219ac47b08fe2d02124c24b08ce0922198cb4b0e562d2218dcb5d0e562d6a18acb1d0e562c6a13ec27d05a50c1e58d902b148d0c16558872b15650c06194837885e30cac178400980123ba20e3d2031565070e23d89f68097071c02580470385080e1a8820285ff199c4e242fb83fa3772101c35313890606348818083eb080c0fa8e0a85f306b46aa42eb8b0a3d22027c6f3009d0b96061844485b31a0c255867281b71a2c06d4097804e078404b42cd9e621e0a165cb530e562d52164caed0e562baa158c3f307ce3482153cb1516260e6458842a593ce12144f440638a323f2428c86c500c5001e292800722990a661d3841c85170b8c17089d484e311ec50742658c76025421441e98afe1b140f4423783c208da12ec47b141106a62a581a8849f093c12e423581862aca0dec34d06a648420d9c1bd0469018e24f81b300c60ea490c41e1815607820bfc15b09fe019c0bf42538aca158c5c8424d96a62d3480b8ae284170c648a3806482c3165c1b1819f033a05840a141d188f628420c0c065064503de2c2847b098502a62cb834101520d8c105819f033a034407b80b9236a0632096c35303a102a67a38167034242248278263015204b42d385a503021b4483c81ef83de1cc425a41ef94021cac4ff412d848e3bdc05491e904c61ab40e4908902ce413c19985250182420c1a3831902b206842cb81ef04a602ac06a91c300c201b434e82db0daa1b4427f811d20f2126c126836d04e204b413789d2825b1bbc2c3871d10ea04b4132427184de270a132c78f052e0c1c13f87ab084627a2129c3411f7d093612689f313a628644f191c5144909362c3871d10f221f43c387bb04a6270c4ea81cb0cce0932129c32705c60dda0f7c9c7140207444fb40a984c61ab48448167209e0ccc29282470342068c05485a70b4a0604368907903de2da45598b1d16ba2bb40e586951c7507be3958ab116360a9c08041818a4a072484481590b2e448c0c291c3030204ac013808d1dea152c27f8ff907fe3b6c74a81ef1c6502a613186bb03920ccc292908902b2091c1a0859704a6)) (q (ReplayFast.packedGroup 6 0x1edc3498777223e116a11dc0cf004e01442c280b504760a1a163c38b1b7d0a1e2848d47050e2a6c07e8aa2850f09d416e8327049e04c456a423b893a14242b080cf004e014405a905d1e66423c83c80f1023a0894349862700f612ec27b87f90fe21d1c41084470b5211fc54c40cf804e3c2c181835f05de152489b8311050e10e2013c2c706f6033c2a4855302aa053c005823b0936009a220c583085627da217cd61169910ae284847b084616a440f87e10ff611c488b8f1a884309ac251441f9e8e2d321d0cf4716b90be6135824f85ba11e20fcc483098506d67ee801e82bf0b74180413b8a12130a082c1bb1ba101be0af828d00a20d8c1bd80cf029e0554037813b06c60dec0da80cf05ea01bc082415f9f8e41248fd8f130a920bd4146805106c6067c8bc81431f82011c06986d902bd06b652c850914b5057e0af82f91a39057e0af919b1bc9057e0fc81ad1c1504ee09d815e820b45ec1898104836b0dec0aa814f00de033c1b1808102bd04168bd824f0209034e06880d303690a960e884831b7e0a921c4cb311b7e2e6a194ce191a1e07c4739431b86361cc4194433186621cc43978b7e86531cbc5cd431d9eaa0f12183c41f08422814804915483eb0bec0fa914e85f739d417d8d1082bf057c8bb424f863a1daa038c071049d0c162e085bd0d950bce1368faa85c30d4c26983fa853b0234013421781320ca20f9c9c70e5e274a0dac1b5030d07ae28c8304814f120c4e34051814e01440f580a503e507ae053805103d607ce7a38a8883d73afc17a80ab14563c5c5598587138e3f1c554848920c20cf4779833315622aac05f872b0a121102049c019012501461708051042e029c2898fd91ee2031c0d58081028a03042cc8367228e06841278d8f02663d1c86286610c5a2b9c57186ad09ea160c1758ae10fca14341db846880a33d1c1708217014e01440598a3680a3085c0538aed05e60b84164838915c60c1c573866700a22b8414e84b515ad01460428631092a07cc02891f70b8e19440f54307842e029c84480c10cce0bac3c5830687131c343338311061e420c2568ae7097a2b5a179c2e101663d1c10b80a715da28dc10b80a705e60b8218bc3530b0e199c269871e860f059c1c48ad685e7161c07280b515ce2b8c2b1847b1dd2002443a850910ca2b940e2902915d50b8610b82f3042e029c18382e1062e468c15682c8860f085c1708307062f16641b386f3041707241a080391e1645cc105818d0646143c3d7430785c2085c0538f4715da3bdc0e98ae285c30b8410b82f3814e3d1c4eb42e19e8e0b8410b80a7146e0bcc8bf8aeb012a43dc57142f3946e2bb416482ab214a2b8a170c2e1042e029c8bf8d6115d628dc421809515c50b867a38217014e2bb47c88a3681d303a48028cf0845301ac114424f81623dcc87240938126009a124c48d0c5d085e0528216834f069c2d44217826e42fc2a4833d05ea02ac18b910e834f207c410887110ca36fc1838b12820714242868b42814f040c28081a70a5a2a2c0538a9506ce16640d08fd9228e2a3c0a7917f0166002c5498a2720e61cc407e85091519029e3978501020614b454581a701ca02cc5478a2708f6029c5499029096a2a341d08a86814f1cbc0818501034e03f40e2850910c62a3443880a7085e2a1a081c501034e040c36181dd1ee203041a58369016a085c3988d8f0cc209248bf80b31486161423d84230a5509268bf842a842f085c7ec8f71018e06ac04080c106d204cc6c7862d0cc20bac3f587bb22fe02cc7db826f049e3dda10bc369016a1b0c56c917f01663edc13782e10685040e29681a70a02040c397873115fa2c3c81680b31e661904522809920de07568699080820714b428081a7020603942c281d515fa2c2481480b3096a158c5818a4515be142412441d58b0a3ba443a887b0eee1fc43fb82170ac611ec2d481d51ef628fc8148509147907560ea902c842f2bdc814905d20f22bd408e86930ac2142478e410381ca085c072858515fa2c2458780b308f6291422082f10a0e142428682db16062bcc09c8102842f02cc77488790e8a1e1c43a88650cce16141798a3b147e11ec211821708da28e41da84950a410bce1b48fb704d6082419b82f320562c1c27f8adc85e70e2456c40b385e636240e4812b0a9a02ca296c0b5034d14ae13584d487170e2c43a4521810a448228cc72f0e622b52289c491026618b4329868486530ca41358efc8a0302940d34249841209ac1a582e103960c043da87b90f021fdc12485a8836f14241d440a59e26412405780a5036d092e0088f9e834f068c0d3824b20c2270a125c1a7034641848bf902913c6276c39786671dd221dc43c887d0e861e1c3dd824b055a26ba125c72f0b0e0d2c1b4826b0412131c06090892116092c18080bf13aa0ae415d8f1a834f068c0d389d113861cc417a8fc706663b4c05589c9003e272c4d6850901f9069e0d181a70152007c28089e10682072428989e30de60d9c2cc86c30072451c0c090c48a273d3c4ed85091dee276439885650b060ea2280c2f5015513fe13782e108f1069e1a581a309fe27844d7873104d614044f18f71018202544ec902b10c61e048708faa812b3f640a78f7103421664379857d07ea069c04a855d094e143e2e081328a030824135858713c21cc41a586671dd2) (ReplayFast.packedGroup 6 0x8ca019c01d007602b406f8077006608348449083061e43c42a580c102ce43440de80510b0e0314356871d10ea219480b80f28027004c09a818b848200da079c06f01e6068c55881d3049903ce4e8812d141d00ce01984830a1201442c385610b52130c40f88711b7e062c785815706be422c1778549049643c479d831103ea03cc169418b95460dec52840338a120144019818b06be09c410781a680ef06bc00e80ad03fe4224106905d023a00ec241849d0a12161c2b08076835f007405681ff21120834845905d023a037c01d849d0a12158411f81a7840636fc17f83fa81bf02b401d801d01be0274106850906c61584019807f03461e5c2c381c3034d01fe785815705de01fc2a481352382063a019c49d0a1206bc1008271202e00cc431811d10e236fc23d847f140627a429a821785de1a8a100c509035e161c2b085a90986283c1de82b51e16055c84582ef0d5a15245fb90f0835f01bc4d789d901fa278206fc01d013a083424e8509015a00ec2c3856120ba424c847816501be046c3f787f1028a05b40b488710ff6208427385a9076a11dc20d82a4815b0074037857d028202b4844908300320c3c0c981d900c201b4841830f02b2434423a914d0daa47448d882fa815b0aac01d801d041a06bc0568f47041a14240a08051090607d62c38561098600260048ab0815b3d1c0a080510a12062c0d7849d13fe00cc08e80ac835f068c0378fb5093a14240a080510afa161c0c581f5015a047401989bf04d60824333824f098e47244f840ad88ee05048d9857d00de3c340c880ad061e06ac2138199227a373c03580610d3a05f436f81ae83eb0144284849d13a2405c0198863023a21c40c88dbf06220c3c25689c48317161c2b084c3001227420a0d1b30236053c0a081aa82370d8c28e819d025600e42a8811a8077007401d818b03ea4344844809d16aa28045308ab303fe210c5b441f5807600740fa820c80ef16a403b882083f3420450841f5893a14242c1856103a216a440f88210eee1fc406f81f5098628945428b91065a026c211827703760884184830b089907d60378a4515fa03f4587418b807600740c5820d211202740b381ff00a2068c1b481f51449062e01d801d031507d64e991e3238a27ca0c5c49d0a12160c2b081d10b5220843f882010986037c10c403b803a46cc2be806f031642240ac9083013a149400c830f032607648e1806100da0b6c28181bf007607d20c5c06f041a1614284821703160aac2c2820d0a12014424e857d050e130c0198483023a3ca4500418b851e062c5008aed03f22da210bc20d093a14242c291b30afa01bc1b483bf0556087c785807f0aa6014411d834b0346478c4e08a250262082480b8695098600cc148886b044611dc3bd8641042e117211dc9d303f22b5210fc2190402130c24189f306920b748ff81308433068c512420180de068c4f1407f9e16055c03f401d8432080400e8f4714b1007610c8201043e02d411d83a1003a107c0e28f4716b508ee10c8201043e033c7ee8b5d062e2c5210fc0271e8e2aaa100c219019e009c0728585016a080410f8f4714b5087e2b080510a12087c11d83591e6a0c0211dca610752295a100c219004e0144072820104760a0c16183611e8e2d82161cf4716c50a0e11d80cf004e03947ee8b63162e246c170423b804e03947a38aac8403158410c80cf004e01442c280b500de142411d820105060d6479a837a85072c741d48b12840314242b08585016a08041418dbf10ea21ec43287f70b5211ec7a3824c85070a0c07e82879e8e2da2141cf4716a9080624e85090ac2161405a905d1e663f7408e8099040236fc11fc87500ef1fc403b420196aa11ec10085a88477142410c80cf004e014405a823b152e2a6c1ac8f3501ee2a8a11dc219004e02d47a38ab3074a2aa210cc0cf004e014405a80e5064e351c10c823b14f228bc5398a6b14963ba4358812d04fe0b741278877047e0b0a11dc0cf004e014405a80e504762cb45628b8105ba0b341788b948477033c0138051016a08ec141828716662c941b78b30850f09ac19382dd049e2e6c1788b86850708241358027019e0144193905d1e66047404c828705062cca11dc32715962a7413a824e8433009c0288327019e039410c823b14fe28c45268ee905ba10b2181c26f1eed08ee2b080cf004e01442c280b50a12087c11d83018ac20c04774800910ea11ec432901714dd0c0654280f714e108ee05a8585019e0c04013805120ba3ccc08e809904750c0652983a9149108ee193823b09fe29c211dc47b0b5220843c787d70676111a10fca35145a0e945144219819e009c02880e504760864166821f16720d8459b421f84d60b748e28301043e2e82166c20904d6009c0678051064e039482e8f33023a02641438b3905073ba443a8777050508662b08027019e351c0288327016a039455e8a9f084611ec13f82dd06062b3c34a81310c86369410c82cc860703940678027153e0b7482e8f3320f240b408e80990d26190413a90208477033c01380510b0a02d4284849d04760c0c1c5837b8ac210e423d80fd06f510e6595836116510e2e13585090ac20c9c16e824f238a0c045c890190f710dee0048b3e8607158482e8f33023a026483c902d0d26190425d845320dd0a1e104826b064e0b7425b8301088e)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec038805b08fe0cc2056c00b004e02b4023c4950c62021429a917123ee011c7a785a500e1011e7a3831b0212142402340ad814a3d1c0058331059214348ee82cb004e033c27d80b306360e6c24e8399015a2da455884d1163502b634a85548017144c0d28731004e160c26c8d8f0b320d9c7ec90c509f602cc7b886610cda451c0a2814f0d5a030400580ad16f206741b58375034e0edc275908508e5069e5b78ab914d2108c26a41a59ac213646c7859906ce3f6486284fb1ee219843369147028a053c35680c1001602b419a8583034a20043a282eb08e60edc5a041a58206160c2758f1b076e2d0a0cec47b08fe2dba0b2c1bd15660d3c58e40cb81660072050c1331ee23f6406580c70caa053c0d580a10365037e05a80de800f18ac00340aba19202aa0afc48304b904d690081c6825f194c12441298a0e0ac205bc0b709dd041e0288a90820b0a3402840fd8c6213da038c085092a01c2003c6c50a4a0eec003841c81e728147e640ad810a125431884f5078a041a038c6310a6a479c1778306808f08b470b401d808e0d9c2cc8071003a02b411840dfa0e6050488340ad8062011a037c1572339011e038804700de43440da406f803a011c0388247017d018e0ac8575093e165c0318425105d011e06f804701e601bc00e8ef3062204bc187813920e60a842978217015a05140d18105148d01be00e82a100de068c51b40df81be03cc023806f003a40a415080fd027214bc10b81a302522c6c8888b12825341cc09c8ef3061e0c44097852f015a0514082c27f05be3e6a07ec1a315c64444575404781e600747798311025e0c3c09c9073054201c40378047135e26cc2978217015a057c4d8404781e6037c02340ad84820662023c01d205201c487f8ef3061e04e483982a100de166c297821701fa04d40948105008e1544056819d02bf09fc16e839e826b27dc1c6914513c904a683981390c6214bc10b8ef306260c3c26c828b0252092c7e08f9f063a0a62094cef306260c9418782a12052067c0cc85511f721a4c094917b23a104a61a6824f034a27c2023d0731de60c3c24c81050aa2067c7cf80472225041629781390af23ee426786a508a903f64ec89e1058e2752079c01d054203cc07e81a314c103f600e902901be03cc15081a316aa44445b440f381be00748398099205201c44e08a1106da289443586430fb607e206fc3f5003902ee13b8104815b11fc4f3409596263f74594407189f60072019c327049d0076056801d034201c403b80bb0d8602540798d6101be03f40198129065e0b7417889b904e60d0a019c033139503ce8bf8ac914ee0cb46b080f2825327e40d3816481fb06b44f540df9412068c5a640ad80e202ec00e807722fe01bc05640718176007403b8fd9029e0d9c2cc91470d863dc40d0917f004e13a40058051026a3ffc0388b5714e62b145c08b95165a0b741784071803a0d9c2cc91471fb2053c7b884e902520c9409a800b1ffe02040138051034201c405d86c301be03f428681330c5a13d458f84ab168503f60af801d22fe1b0c05d802700a23f640a78f7109d204d41b38599228e002c7ff8129064a037c0798165095603f4525416581fa29620afc01d0d8601dc05d802700a23f640a78f7109d20d9c2cc914702520c9406f8a6b164a108421740f394ee2d6c2108b3081bf00741b38599228e3f640a78f7109d204a4192813500163ffc013805122fe01dc8ed80bb0d8628bc55d8ac9153a2aac32182dd0692031613a8ffc8177025400e80771fb205147b880c10d8606848bf8d6101760834062805101e614242c18561090610ac06f40f38a12160c0288561090610ac2618ac0818b00740d080bb041a35847ec86c3012a01dc0a28f71018245fc284858300a2158422080c50856283c4f489b7238903164e889ad01fa272205dc01d22fe06843618077012a01446b080bb018a0d9c2cc91471fb2053c7b884e902520c9409a80810b0a03cc80b869510d221bc3c887bb02be061c283853501ee130c23f8b6a82bf0b6c1818a5b20622c5a079cb61166e108453e40c58ac22a7c55e8aad159e28c416e81fb0766108c23d864301ee12c47fd40bb818a14242c1801d1fb2053c7b884e901020d9c2cc91470016358404a80510ac201dc0a280c10d8645fc21580bb01bf15842d484c3105229bc5a98b290f76057a062c583003a3f640a78f7109d202041b38599228e002c04a80510ac201dc0a280c122fe10ac28485831582130c05dc477021d0256018801c80ef02d40a080948067068c555401d8176007403b80331e8e068c06240bb803a00cc7a381a316b9007603b80510066007450c89b913960d4c774866710f21e1c7a389f904d6037c7d580bb0419037e1a9832d04d6093c7d591c913d503165558f9114b101de06284830066050400e809d041a01bc01d91db00ee037c056832f00fe03cc06285850b52068c0b28f47034d06b68888a4a834f44440d641658282107a079c81f104221c44328dbf0e062c943218a4a81bf031400e803300de00ec04e820d0282120c8ed809d0b0a01fc1c4887b0fee068c2d48f472415031600e8033028201bc01d8077013a08344dc8a09142e0714431887100fe1122056c9db147a2bd48888b0080ef28645cd8a7922222e1a01dc14106c61bc482e857f02ca0d1409590f30422) (ReplayFast.packedGroup 6 0x3d3c06586f90152007c05680b700a2070c053801b03a62d3205bc01116ba2d540288489003502b6005801d1dee3d3c06586f90152007c2c18565002228044fc89f7036e271a004c0b7017602b47a3800b003a3bdc7a791db01ae02a42c3920b16a602e4244800881773d1c056800b019627fa05cc00b03ee007205bc011015a0a1a053c0a71562006c55540b182ae37fa056c00b055a0072008c03100220142010c3110355006e2c1800b0275004600580cb06ce166414686f3001600740fb820a8017006c83080110036014411c800b0075006e7a3801b002201441b180b1001616942d3809d05ea02fc7e3813d20923c4c76981a50a92008418d8423033e05140608fc1210e034c1db85350661025606c848d08b9006e008803100a10046146800b00360ab401d80950346006c799809920ba0474005902d0c8241e434982ad055607fc8148f470b4e167c2d085a50022422484580bf02ca02b413f80b90dde02ec07e80b70a6a036c52c849d0186108c5f5875081b70cb406d40fd824e2aaa06dc26d23a502ee3778aa914ae0cb40ce40b99566298409a8b5504120cb40ea8226815b2a5c5898a47214a2c7204ac01b051a0ab4005803b00360ab40088f4700160e3c81481811e66026482e811d205a190483c8693055607fc2d085a5032a422484580bf029a127408484bb06f227da00dcf470b4a0044146800b03de068c00d809d00fe07dc0a080bf034e0e6c0d2827f013602545b486b106a202e418d80ad066218c429a8013028a040c16d80da80270d8c08d8013033102e6146852f20e63ecc05d409580163d1c00881ef003607dc1cd8141034a005604d864321c61f7c3bf801480373d1c008800b03de16940f580b901523bdc05f81a501fa069c00d80598cce3f443f391bc803700440058f4703de068c4a58b690b4a02e407e81a702ca3bdc0d28f4f063602a405f834103d6169c2cf85a1046a108c34a832f0dda09fc24e81cb05be006c184854706fe1e8c3f180950582138c121401b85be072c211827f0a861dcc122812103121e143c487810f3a1f7402c80950582006c12140fd9dee06947a7831b001602a405f82ef21163c2c0ab80190a923bd404c81e10452018416a81850d5a14d40568330817300447a381eb001607bc0d185a707360cb41368209017205940d3827f020a1bbc061866701f904167a380110172069c13f800b03de068c0b281eb07360824136832d0b4e16845b4810506361a548b281a50afa02820d5c1d903250286196828d00de06ec05041058dda0fd483981a50132190c21e40b980223d1c0f5839b0412002c0f7826d065a068c2d382ef2116055c1af80c101722da43778353088a1c4c356827d020902e67a38011001607bc1cd81eb21ee02e40d2412f893a06440c9811d03b212ec11487ef05aa1fec12c40b99e8e004400581ef07ea3c2c2a48385017e0d7c17781eb073609b4146806f025e06ec19880b9076e373206dc0db060a1b9a097c6310a6a04bc06d41a7862a1cbc3988b3e834b0b2c3978b550e622e420cec6670209065600581f28303002c4fc872f1431053600589f30e5e279201cc341228e072401c818080233d1c008414988520252084d0790d2601c2082c0c3041209b407ec2510a7d028660e80fc80231b0c008409585be077a008c00b051a1694008406f9f6635cc0c740118de600c409983671fb23dc40ee85c10c5a0f0c037801106460d048e881bf01d205bc0a68e6b1a1607f46e8400b9e8e002a02cc3990faa1fbc02c9045055d002e01380e50016028408280950291041600580a102923dec25a810515ce40b482e8f330c82047404c810882930524203872f1741028601880a100a1042652d8b1720aa2ab2050c00b0de6068405085130d8616648628d8f1ee213ec7ec86ad0cc203041328145029e1a3c2ae857f02122cdc3988b168213169c2cf8195155a296c1348108832b1cc440d8b8b0f3e1d141754109955a2d3c52d8209069e43d2081cf3f1e3503f613481bb04121bb41a7827f05be410c37d830c819f09a40e58db881733d641aa806d033102c605c82c8815b12741db80591d424752014c0b12189002e0058fdd015a002c0138029012b1cbc82e812b023a3ccc04c9093055640b432090790d2601442948095154a0e1c56140958e5e41e41a28f33055612842bf82a3205a19043498f3320ba089403d811d0132418481480fd012a29c4595826b0ef1025602580951646294c59982690376132a04ad05d023a3ccc04c83868053002c155902923da417408e8f33013240b432090790d26009c0148aa915564204284849d203900a6005905d0256424c294802700a20aac8148f33044a01ec08e80990afe0a8c83c8345094202b481686410d261be407e8103066a033c04a82a7162a00a421d40cfa3da033c05b905514c1033e82a8a56816f040c09384d1168502b68bf800a80e30c9c799905d0132047425c404784c2111a005c0b5004e002c02380a5016613ec00580710e5e1cc45c88f4706620c6c1cc849d161e12142868253004e14642c184d9073609ac21183b7016e033c59f82dd015902de04c8255187630f416840ad815a02dc17e8195006d02de1aa8eab02e639fa056c0cf19ce1cd401b8355207e06ec0e58dbc80e33d1c00580ad0922431c7e38ef7063602dc164839b0a12)) (q (ReplayFast.packedGroup 6 0x277c8bf8077005a2c2c57c90f7148100461768009000a3c2c36180830a921ab47898ae9069600244ef8b0d0b16030c333872110f21e1c3a282f31fa246fc5204005817a00240088005139e3d1c557801d154200e4569872d006636fc13c8875146621947a79017158d00e600480051e8e2abc00e828d139e00447b8859906ce00b45198039158e41cc06f824a8073002413c86ed0d2a15a403b8abf22ca40bc1848466805b0d9c2cc86f30072431200ec009000a3d1c55789cf00221b0c7858ad30b021cb400e8a3322222afc1fa8083158e1ab490d9016803b1b0c048400580120044023802d04e601c404a801d012e00141fa8b99165e1cb4019400584e60d2c0328009065e2cf45c78b99150609fc09c8004812f002400e8095008e00b41398011012e162c3968033149e030c230409780120044023802d00e2025400e8695012e15f4139834b051a095c59e8a83014204c204bc273006e0196396803300b100de0048b8f22d22a0a00ec009012a01c4023802d04e6004414683411dee3d3c0e480a70e5a2cf45c78b99018615ac211847d0d2a00dc2a4854d0a9e00740aa814f00ca025c0f08197031a0c8c0b5816d0d1a00e43714037893a16241a0819101520474223878d0f2a1f843cc87e908de02dc40d401d801200440388f4f008e00b404a8ef7014e1cb45cc8695093a2e3c23e84230ad6030c2c48b3d051a095c1a0832f0dda152c2a4854d0a9e066c00c8037209e00743c688632356111c10e81b9023a19040c68f9d0482018436e86df03c500de0cd849d0b1202c401b811d088e1e343ca87e110221fa42378c0d016f137425d40b183c220d4030817c815300241a08ef50322026408e84470f1a1e4c3ca87e10eba1fa423780fb002e12ea053c00904e6029c01991c51731029e00480a7167902560048071008e00b4139801106be055c8458f0b05de0a2406080190a92154c2c0809101520fd404186ad0d8e0434058872d1732127434a8569016e3e8401b845f012a04741cb8b7d097e142c1db8364816f00241fa8b991e1616042a482ef2116055c11480612186061418885070a6a131409740b1801202c45cc846114e902c61a5811e81073c2c2a482ef2116055c1af8082815301c40488f0b0a92422c1af90f1062212b2048cf0b0a92422c00c82ef02ae3bdc77a81e10452018405881850d8e14d4369849905b101c6004802d008e004414684d90de601dc3618fd91ee216641b38d8f026605140a780c1220e198413285c1218a41cc25386ad007215742af8071170643dc53a4071801209cc1a586ed093a1a54038820922ca0bcc1718b2680e30024139834b149e29b440d8589086e108c3d083090f5901660048b271086293a016c009008e0d2c008832f005a288c2c5872d00e227bc13f82dd0d620be406e89bd10c60162038c0090e5a422c0608ee908c221d44de886500b33d3c010402d80120a3437980770d863f642cc8367141a27bc0a29107218a09fc16e90730d5a00e450a82c5137a1a54016879a808f00247a38011051a27f40238b6700e22c64358805914ba09b410482e480b3002477b805916a101c60048f47051a00444fe804716ce0d7c0ab908b1e160bbc0608549003201c452e826d04121114356808381620b4c11483111f42064a038c00906823bdc7a78ef503222d445ac81e1023a15ac7e8849d0d2a01843f181850fe241ea023c0091e8e1bcc03b86c30b320d9c5a890c521ee00e452e4021a02e2852008c0bd0021006e7ec80211ee10046004801b00222b4482e90291e66047456380991fba2abc15582ad20f240b455f81ff0d2619042b3908b2046011c550401b817a006a010c08306ae05b4046886080370024008801b04e601c40488ba301522a0410480b70afa030c22286ad0d622cec1af815705de02c416981510452008205bc0090022006c038809104e62e8c0548a81214a2e32054c0090b161bbc77b8f4f171a2e5c24e85671fa245bc21187e306121eaa048c00904e61364378857f068a41748148f3302560aac83c902d055a43c434c80912116129c2ae8581015202b4593810914d902b60048667214a45bc2118a75149e0c242b384808153002415681791505029e0e98b2680e30024008801b04e60d2c14686f300ee1b0c8bf859906ce2e346c786610e4a10dc01c82091501006e004801b00e23d1c5b2407180123f745b382ab055a01465a890a514b9006e0048d6122fe2d92008c0090022274409f89ce802302f40048a211fba27f40049093051a41e4156869320ea26f400d8010800b0824376856b0c86026c8b282130eda1a4c3be85450982001200ec78110220c24122400b8012002a00dc009137a0bbc14f401180e227ba005c1bb149d002605c80ad00a200240d1800b0196007405480491e9e3bdc00889cb1392142407b40118016007477b8f4f002202b42b280510012068c06580a90092160c00d8a0902be029c3338ee908460ea4060887921161d144f5846d04fe0b7426e8f9a8037002c00880ad06c20142008c0ad00a200240d1800b01960074054804900223d3c77b8a1903a2006a056c0ad0012068c00580cb003a02a402485831e9e3bdc15691e913a2285c0db8a0e815b00240d1800b0196007400882ad1449029e008800b1432272c0968a0880133d1c004800b003a07dc005801d1dee) (ReplayFast.packedGroup 6 0xb47a38b10805b0da4062802d13cd01663768423202240ba00acdd50df63762003c007002a418406b8fdd0041002e00580ca802b001c7a3805901ae0054054405981ae3d1c0944007800e01b4052800700da016407280aa80b3001c7a380a900da0254059807f0266009c06080590d62136407b826b08ae199c62a8fd3189904ce060825b1b1e431407b86610d5a0522003cfdd019a4184003412f82fe0782096c0ed02570084094c005066602fa06dc0d720920082031c43110e63c1406d405180a201ac1a9806280a30d341a58050824f0b3c0918728824b100c6f74041808233dc685404180820fa41ee8e54824346b40908e6107e6398a090c3dd07be39aa041c07f019a020a08ec52f016d046e2088043200504161f28104821b0c7c1e0410988b60d141158f328013002426640cd8012033200bc009002d041600483a2820700248cb41018012412a07fc0090f7903f60048b3481f7002451940f780122b42076c00913f9037e004851081bb002428a40db8012122a06cc0090a2d034e0048aa08197002456d40c580122c82061c009163103060048b3a8177002459e40b980122dca05bc00916b102c60048a7a815b00245bb40ab80122e72054c00916c9029e0048b50814700245a340a18012290204dc0091609025e0048ae8812b0024585409180122c32041c009137901fe0048a8080ef002452e4071801229d2036c009144101ae0048aae80cb00245bd406380122d9a02cc009174501460048ad280970024541404780122db201cc009140d00de0048af080630024533402d8ae63c4c010402b80122d9424b800907062d92008c0090042001c5108005041a00b450680630062288c396802b002100c600281a1041900b60048021000a083401681a1144500b60048021000a083400e89bd000e2884396902b0057218c4388ee9013a273a003c02120ba001410685250afe0dc41558009000a083412f8525211e41e423580070db605d424c8039140d0086002820d0a4a03b4002820d0342002400a801d00320aac5b28ae914ba15f4002820d16ce059c04e8b1900422abc0508f9080330014106852501da002400c8015003a29745a88b65006600c401b401980120054002820d0a4a00742bf825f0096423c1b88007093200b45a34015800a083429280ed000a08340d08005041a149400e90892106027400c830f004200ac2be819303b2470c030801500d61b547d98fcc80570074002820d013a0084841830f21120304123815902ce011c29290f103521ab4028802b0076002402c872d171e43dc569405980122e345d190a515a100ae00490ed005501460048167232d011e00e800509fa083201dc00903c9001e00380f0807308540948039086a0f9475c403987e247d2019c00914ba06ec57440218042002438740318012297413b89fc805b002452e89fd15d22d440dd848700b5008600489fd137a09ac4e7401d9e8e07dc00483411de600141068525003a1ab436081e90d9202f4844815921060064060834700620b6c010915d006600e4195802d0e5a2b4c5868b99167a0e4434a827f0f1a0a6c08e818a807300245688ba3223244a2019c00922ba2abc58c810116cd008600489cf13fa09bc0104031800a083400e817121060c648448019068214948e18236805700ac016c32b06ee1ed4438912700122b4c5868b99238a2cf2015c00915a22e8c8af8b8c804300244ef89cf13fa288451189ef142a1cb48e2401d800a098c106401582b601b48a640118012277c0108a20800b00448328137000a0bd400e801520923f1c789854906c6067c7e0821b030e1a9c36c853501fe0d6a00ac2f5050a0492008c0bd0021004e0518b4080230024002801300562ba400a8031161a1cb40088b0a802b004c002800913be07dc0a0803b14822be48888b0a802700140158009000a004c00a802d0e5a00cc00e80311506050413c8b8f037600de87190d322d500ce0048015002600b439680050062288a016c02d002a004c0028037028200240fb803100722c9c5c78a6d04f200ca01cc0092222293c541827b006500de004802d002a004c197800513de0b7400e89bd006e05045064037869215ac32180c4802b0024009800513fa007452e801502822d42016c07f000900760fb80048027002400284d9005a1c4401b8327003a288403f8b3b04fe0b7435881f702820d8c5408b8d04f2026c23e81bb0072016c24c85350c62004c0a28155029e206c3cd879d0eee1e3c43b8fbd04420a5c8de8693040e19848b386e102de0ec41e48e1704ce10742598143074e2e5a01cc1c1200a355c7d98efb060a33546b181f11ae100de004800500222d92016c009000a00740188ba2803b0014008c1f70075001605e8009000a004408382f520c23f1c7898ad1157e15242af8f0b1d7e02ac78b8aa1155e28cc56986b121da0cac321858b0e5a472c38e40119e8e004400e82f51f8e41240558f13013215242af8f17005a00e402380370d26449441c4037865609cc01b872d00b24514380404780123f1c0288b66807300244fe8a23141a26f43968450805b00247e3906114422e3454090a5174500760048011000a277c574801d161a00b4585872d00723e44520403980123bdc0e98af8805b00240028011003a2c342c589df15d209cc81482ad055602b457c401d8012))) (q (q (ReplayFast.packedGroup 6 0x372c2f584a5009a110c6ec82e7200636e425484c900ae376c7b186890c160afc06f80690d6d00560058dcd0006337c0038dd1001f0fdc6e5800f0305002e0018cdf0012369c02980071ba203c426e801701ba376c4028f750252180401840098012374c0018cdf000e374400580090c62374a005c0f103b63732004c00319be001c6e886231f9a08141678dc91bb6214400b8dcc8007002400183f91b9a10446e986010036002c02d80071ba203744028f7508ca04a46ba846300be0052001c009010a000c6af801b0016016c00f80e3007a0184106808d02c2035200fc07b0011000e00d800b00b6002407780030026103c0244003800e37440048dcb006a002c02d8431003e363407780990036042c01b8dcd083201f40018da7004a1ce2001c00900fa00fc005805b086200d400d81150006032404490991b72017c09487cd0ea6027a01bc00b0012372c02d80ef080a018c6e9401f8962036479b812a8037006c002400b8012001c6e8841507fe102c6e98dcd1b9603fc6c6800b09ba05a46d3401b810a0022005c0071ba2002420a8dd30816372c1ff8dcd0c0203fc6c681691b4e037402e801a8013001c6e8801f1b9a03b405c80ab1ba6016c6e58f53091e002c0038dd1003e37340768dd30172016c33c8dd71bba02ac6e58f530922123c02190911b7201942ba844316e200046e480471bb6013c01b8009109a0ae427c8da6809f007c03a4009800e374400f8dcd01da374c05c805b0156372c0218b7100ca3d4c2ba90911b72123c33c84911bae183402f84a9088600dc24f804f01be20143b781cf047a199c1c28008808f1ab426d8713057600dc281831f02d213c405d401f8ee2011c02d8067000e37442de86131ba6046c6e58043003e0eba023c0071ba2011c0498dcb0f9e374a02ac85b1f9900c636a8dd2804b3f0c06e401b9f8604a2007c4af1fc23cdc06c40078a6a001c6e9801b1b96003c02d80c5013a373402a8cde801f006c6e5800f089e112c0038dd3004a37340828cdf02ee063a012c01b1b96003c221844b000213b407c80071f9a006c6e5800f0086019c00fc491010d006e29280071ba6048466f80ad024a3732007c0071ba6003c66f801b1b9602b46e685250249006e0078cdf0a5e0092007c0071ba604140908dcd1b9614bc29283ac800f14cc0078cdf000e3d4c6e586df1b92105c6ee838106e6029c00d811c800f003c66f807f082e001c6e684910a4a01b4018801e80ff1b7c0078cdf082e001c6e6805b0152372c7e28dd9028e36340328dc905660a4c28d80310135003e03f800f00b6001c6e68413016a372c3ad8d5f028e039c009849120020eaa03fc00f00b6001c6e68413016a372c3ad814710c1003e0038dcd01a210346e580f5001d01f6303860d002b375c0918db8801f01fc6ea867508c6375a003c401000e3fac66f801500b6045c6e585eb0a3e149c846800f2005005600384f302a637da003c4f31b4e184c20086df0da61b646ee8dc91bb60af403e8dd70cea005400382d500e641da03ec6610e26043405d82d500e625f202cc0a3001a374c02c8dca80f714c4009400b85de0bdc05f8013011602fc0098027001501d60188dcc801702fc009807b010a05bc0bd817505ea439c06682db00ea4014061807d007202c4060800b01a6032c6e88d8d1b4e36e408981cd019e13640d0814b01761d9439688050262037a067cdd101fa13747b182d71b9902c601c80cf014203ec0e58dab1c2a36446dc82951c321b4470e8e1b0076137c0d080b0819f033c0dd8095020e072c7ec80910e5a44b2067c0cf1ba2369c6dc80f7057e376c36a8ddd1ba61cb407680091b9a068435f83c68187030c03b806b0066033a05fc2f705ea008203ecfd9020100461b4801301b600440028f131f8e02fc2a58549005a01f409740dd87960372095c3cb073903661e580d882530f2c1dc400d87d20032090c3eb0019046e1f3800c822f0f94006410987de0032082c3df001903c61ee800c81db0f6c00640d187b20032062c3d7001902e61ea800c816b0f4c00640ad87a20032055c3cf001902a61e6800c81470fcc006409d87e20032049c3ed0019018e1f18062811f0294094407f805e041200cc0d7003100461b480108043035c010402b805627fa032c5eb023501662f584e08083003402083ab0241011e1f0800c807309d413780fa806f02fc829801e805b035c0168005003e4124844809d049500c61db800c805b1be40038281067e1bc4016835d05d2058c21f402d86be0a04378802d20ba0aa4084402da1261bc419f90df06be00b40cf81990a9206c40478192805b452c049401b87320032009cf4702523d1c00880ec801b3d1c01880a3072600dc80980311e8e00dc2b989f500262a9c00d800c80273d1c01b803103ce004c52a401b9e8e00c44fa803700362d2c2c68b4106a6199c7e890a50e8a295443c802c8037407c00d402d8a3e045c390802d0419004e0188b4108fa00dc2b9859302ba0c841be8b4901a2004c0eb8ae10ada41c201bc0311e8e028a018c0bd06d200c40958038806302940728037019a019405684fb016a02cc05c8047006215a424e86950b12190c02c807f04ea314203fc4d718920dd4668402d8d6200b2036c6f900da02f4003406d817a0ce406680f10c4e001421980be805b00b480980c4805b) (ReplayFast.packedGroup 4 0x1e01380cd0376041c04a86670412001c39683370205003602581bb0121002e004800b1e8e035c06680270056029403b806b04d2025c01980011aae01bc6d49005199e15e41948695016d002e7a3812c80073d1c0048003002500260598f47011e0072003c32b0e5a0e52002cf47092a124c009848d025a001400c8523026e0042002c0050419000e0108fc7005900060018cdf0002372400382051ba5001e0008dc90006337c0048da700a6001c6e8800b1bb63d8c00b82bd1b9a003406e83f707fa20144078dcb00b61d943a7802f03da11640a580791b72363408880eb01c201cc6af8d75008a0a72006c0071ba2000c66f800b1bb6005c6e680011b923f2c204400b800237240018cdf000e37440f68db90c6203c490b8dcc8003000c66f80071ba200040518dd30daa001c0048da71ec6376c0018cdf1ba200040518dd300163734309810900b619e433d86db1bae37546ec8ddd021a01b430286330bc21bec3448713134a08ba000c00319be002c6e680071ba2003c001800b1b9a00246d38007000201547b140018006337c0008d8d001637340048da7000e374406e88050eca00347fa4001801637340018cdf0002374c0f88db900e61884859400d856e03ca000c00b1b9a001c6e8800319be00246d38001002a0424006805900b6)) (q (ReplayFast.packedGroup 2 0x3d1c27d80270072001c2728000800b000c006830f067a002c00480270072144c7ec8f710b32049c06384fb01ca14140148081015e043c002804102e6008c074400d8012000c00680a502310036004800b0006009c01c8f4709f602948d88001000f003401380510072033406b8007014201c4041803b023d) (ReplayFast.packedGroup 0 0x5e80090016000c006833d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27216 : (runProg 6 (evenMask 217) (s27216,get4 s27216 0) p27216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h78 h79 h80 h88 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1007 20),Z4858,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1852,Z6204,Z1852,Z1852⟩,⟨(R u49 Z2578 49),(R Z7545 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3991,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),Z6556,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7689,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,Z4451,Z386,Z386⟩,⟨(R u29 Z1474 29),Z5636,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R Z6817 u128 128),Z2238,Z2238⟩,Z3181⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4656,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5796,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2382,(R (R Z7117 u88 88) u128 128),Z2382,Z2382⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z4896,Z1116,Z1116⟩,⟨Z1870,(R Z6404 u88 88),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7581,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4027,Z270,Z270⟩,⟨Z1343,Z5527,Z1343,Z1343⟩,⟨(R u109 Z2116 109),(R Z6600 u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2984 124),Z7725,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z479,Z4506,Z479,Z479⟩,⟨(R u93 Z1497 93),Z5667,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2276 124),Z6840,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3237⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4707,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1736,Z5862,Z1736,Z1736⟩,⟨(R u16 Z2451 16),(R Z7264 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z5438,Z1155,Z1155⟩,⟨Z1950,(R Z6460 u88 88),Z1950,Z1950⟩,⟨Z2734,(R Z7622 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z300,Z4343,Z300,Z300⟩,⟨Z1381,Z5557,Z1381,Z1381⟩,⟨Z2162,Z6656,Z2162,Z2162⟩,⟨(R u124 Z3031 124),(R Z7762 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4535,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5708,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2306 45),Z6856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩,⟨⟨(R Z931 u84 84),Z4812,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1812 u103 103),Z6017,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),Z7494,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),Z5463,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,Z6500,Z1976,Z1976⟩,⟨Z2787,(R Z7653 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z360,Z4396,Z360,Z360⟩,⟨(R u20 Z1418 20),Z5598,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2203,Z6795,Z2203,Z2203⟩,⟨(R (R u124 Z3099 124) u128 128),Z7810,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4587,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1592 93),Z5741,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2330 45),Z6951,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨(R u20 Z991 20),Z4836,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,(R Z6124 u88 88),Z1829,Z1829⟩,⟨(R u49 Z2527 49),Z7515,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),Z4869,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6244,Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z7554,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z194,Z4000,Z194,Z194⟩,⟨(R u93 Z1293 93),Z5510,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,(R Z6565 u128 128),Z2045,Z2045⟩,⟨(R u49 Z2895 49),(R Z7696 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4467,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1480 29),Z5642,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2243,(R Z6821 u88 88),Z2243,Z2243⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4672,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5802,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7165,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3542⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1121,Z5419,Z1121,Z1121⟩,⟨(R Z1920 u103 103),Z6416,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2660 120),Z7590,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z277,Z4043,Z277,Z277⟩,⟨Z1349,Z5533,Z1349,Z1349⟩,⟨Z2136,Z6612,Z2136,Z2136⟩,⟨(R u124 Z2988 124),Z7733,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4514,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1502 29),Z5678,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u76 Z2281 76),Z6844,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨Z2456,Z7312,Z2456,Z2456⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,Z5445,Z1169,Z1169⟩,⟨Z1960,(R Z6473 u88 88),Z1960,Z1960⟩,⟨(R u120 Z2762 120),(R Z7633 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z329,Z4350,Z329,Z329⟩,⟨Z1394,Z5570,Z1394,Z1394⟩,⟨Z2180,(R Z6672 u128 128),Z2180,Z2180⟩,⟨(R u124 Z3035 124),Z7770,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4548,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1554 29),Z5715,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z6864,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z936,Z4817,Z936,Z936⟩,⟨(R Z1817 u103 103),Z6032,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),(R Z7501 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1202 20),Z5471,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z1989 39),Z6516,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2815 120),(R (R Z7666 u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z365,Z4403,Z365,Z365⟩,⟨(R u124 Z1443 124),Z5603,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,⟨(R (R u124 Z3104 124) u128 128),Z7835,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4599,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z7003,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3430⟩,⟨⟨(R u20 Z995 20),Z4840,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1833,Z6140,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z7523,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z4875,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6256,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z7567 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5516,Z1321,Z1321⟩,⟨(R u120 Z2072 120),Z6576,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2934 113),Z7702,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨(R u93 Z1485 93),Z5653,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6828 u88 88) u128 128),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3211⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4687,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5816,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),(R Z7215 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),Z5425,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z6432,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7604 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z285,Z4314,Z285,Z285⟩,⟨Z1356,Z5540,Z1356,Z1356⟩,⟨Z2151,Z6624,Z2151,Z2151⟩,⟨Z3018,(R Z7740 u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z491 78),Z4520,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1509 29),Z5691,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u124 Z2285 124),Z6848,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3280⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5988,Z1762,Z1762⟩,⟨(R (R Z2487 u80 80) u128 128),Z7359,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3850,Z88,Z88⟩,⟨Z1173,Z5452,Z1173,Z1173⟩,⟨Z1967,(R Z6481 u88 88),Z1967,Z1967⟩,⟨(R u120 Z2771 120),(R Z7640 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4364,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,Z5579,Z1407,Z1407⟩,⟨Z2185,(R Z6685 u128 128),Z2185,Z2185⟩,⟨(R u124 Z3082 124),(R Z7786 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4552,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1566 29),Z5720,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2318 109),(R Z6868 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3372⟩,⟨⟨Z979,Z4824,Z979,Z979⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R u113 Z2517 113),(R Z7505 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1207 20),Z5480,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z2001 39),Z6535,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2822 120),(R (R Z7672 u88 88) u128 128),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z369,Z4422,Z369,Z369⟩,⟨(R u76 Z1451 76),Z5612,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2223,(R Z6806 u88 88),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7848 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z600 76),Z4604,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1624,Z5760,Z1624,Z1624⟩,⟨(R u109 Z2358 109),Z7025,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3503⟩,⟨⟨(R u20 Z999 20),Z4847,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z6156,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z7532,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z4888,Z1107,Z1107⟩,⟨Z1865,Z6284,Z1865,Z1865⟩,⟨(R u113 Z2613 113),(R Z7575 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨Z1329,Z5522,Z1329,Z1329⟩,⟨(R Z2078 u103 103),Z6589,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z2973 124),Z7712,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2271 124),Z6833,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3232⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4702,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7241,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,Z5433,Z1146,Z1146⟩,⟨Z1946,(R Z6452 u88 88),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z7614,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4327,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1368,Z5549,Z1368,Z1368⟩,⟨Z2158,Z6641,Z2158,Z2158⟩,⟨(R u124 Z3026 124),Z7748,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4530,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1530 93),Z5697,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2298 45),Z6852,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3321⟩,⟨⟨Z883,Z4806,Z883,Z883⟩,⟨Z1789,Z6004,Z1789,Z1789⟩,⟨(R u49 Z2499 49),(R Z7489 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3856,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5457,Z1192,Z1192⟩,⟨Z1972,(R (R Z6489 u88 88) u128 128),Z1972,Z1972⟩,⟨(R u120 Z2775 120),(R Z7645 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,Z4378,Z354,Z354⟩,⟨Z1412,Z5589,Z1412,Z1412⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R u124 Z3092 124),(R Z7795 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4568,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5733,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2323 109),(R Z6877 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩,⟨⟨(R Z985 u84 84),Z4829,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,Z6088,Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R Z7509 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3884,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1215,Z5493,Z1215,Z1215⟩,⟨(R u39 Z2031 39),Z6544,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2872 120),(R (R Z7684 u88 88) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4432,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1470 29),Z5620,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2234,Z6810,Z2234,Z2234⟩,Z3158⟩,⟨⟨(R u76 Z607 76),Z4620,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5777,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7088,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3530⟩,⟨⟨(R u20 Z1003 20),Z4852,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1848,(R Z6188 u88 88),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z7540,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1008 20),Z4859,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1853,Z6208,Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z7546,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3994,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2039 39),Z6557,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7690,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,Z4452,Z392,Z392⟩,⟨(R u29 Z1475 29),Z5637,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,(R Z6818 u88 88),Z2239,Z2239⟩,Z3182⟩,⟨⟨(R u76 Z615 76),Z4667,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5797,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2383 45),(R Z7127 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,Z4897,Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6408,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,Z7582,Z2628,Z2628⟩⟩,⟨⟨(R Z273 u14 14),Z4028,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1344,Z5530,Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6601,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2985 124),(R Z7726 u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4507,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5671,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u76 Z2277 76),Z6841,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z797 16),Z4708,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1737,Z5868,Z1737,Z1737⟩,⟨(R u16 Z2453 16),Z7272,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,Z5441,Z1158,Z1158⟩,⟨Z1951,(R Z6464 u88 88),Z1951,Z1951⟩,⟨Z2754,Z7625,Z2754,Z2754⟩⟩,⟨⟨(R u39 Z310 39),Z4344,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1382,Z5558,Z1382,Z1382⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z7766,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u78 Z504 78),Z4536,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1535 93),Z5710,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2308 45),Z6857,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3333⟩,⟨⟨(R Z932 u84 84),Z4813,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1813 u103 103),Z6020,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),Z7495,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z5464,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1983 39),Z6504,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2801 39),(R Z7654 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z362 16),Z4399,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u20 Z1424 20),Z5599,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2209,Z6796,Z2209,Z2209⟩,⟨(R (R u124 Z3101 124) u128 128),Z7818,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4588,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5742,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2331 45),Z6969,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3420⟩,⟨⟨(R u20 Z992 20),Z4837,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6128,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),Z4870,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R Z6248 u88 88),Z1857,Z1857⟩,⟨(R u49 Z2590 49),(R Z7556 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4004,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,Z5512,Z1304,Z1304⟩,⟨(R Z2056 u56 56),(R Z6568 u128 128),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2921 113),Z7697,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4468,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1481 29),Z5645,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2244,(R Z6822 u88 88),Z2244,Z2244⟩,(R Z3207 u128 128)⟩,⟨⟨(R u78 Z715 78),Z4674,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5805,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),(R Z7169 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z5420,Z1131,Z1131⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R u124 Z2662 124),(R Z7596 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 Z281 78),Z4044,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1353,Z5535,Z1353,Z1353⟩,⟨Z2138,Z6616,Z2138,Z2138⟩,⟨Z2997,Z7734,Z2997,Z2997⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4515,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1504 29),Z5679,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u124 Z2282 124),Z6845,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3267⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4732,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,Z5968,Z1759,Z1759⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7320 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,Z5447,Z1170,Z1170⟩,⟨Z1961,(R Z6476 u88 88),Z1961,Z1961⟩,⟨(R u120 Z2763 120),(R Z7634 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4351,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,Z5571,Z1395,Z1395⟩,⟨Z2182,Z6676,Z2182,Z2182⟩,⟨Z3051,(R Z7775 u128 128),Z3051,Z3051⟩⟩,⟨⟨(R Z536 u12 12),Z4549,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5716,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R u20 Z941 20),Z4819,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u113 Z2514 113),(R Z7502 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5474,Z1203,Z1203⟩,⟨(R u39 Z1996 39),Z6524,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2817 120),(R Z7667 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z366,Z4415,Z366,Z366⟩,⟨(R u76 Z1445 76),Z5606,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2214,Z6800,Z2214,Z2214⟩,⟨Z3105,Z7844,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z594 76),Z4600,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u16 Z1616 16),Z5755,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u45 Z2337 45),(R Z7008 u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3469⟩,⟨⟨(R u20 Z996 20),Z4842,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1834,Z6141,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z7524,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z4883,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z6264,Z1861,Z1861⟩,⟨(R u113 Z2604 113),(R Z7570 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5519,Z1323,Z1323⟩,⟨(R u120 Z2073 120),Z6580,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,(R Z7704 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4479,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5654,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6829,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3216⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4688,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5838,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7227 u88 88),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z5426,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1941,Z6436,Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z7605,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z287 78),Z4315,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1357,Z5541,Z1357,Z1357⟩,⟨Z2152,(R Z6628 u128 128),Z2152,Z2152⟩,⟨(R Z3020 u60 60),Z7741,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u78 Z492 78),Z4526,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1527 93),Z5692,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6849,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨(R u49 Z2492 49),Z7364,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3852,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,Z5453,Z1186,Z1186⟩,⟨Z1968,(R Z6484 u88 88),Z1968,Z1968⟩,⟨(R u120 Z2772 120),(R (R Z7642 u88 88) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4366,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨Z2186,(R Z6705 u128 128),Z2186,Z2186⟩,⟨(R u124 Z3086 124),Z7789,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4556,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1568 29),Z5723,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3373⟩,⟨⟨Z980,Z4825,Z980,Z980⟩,⟨Z1822,Z6072,Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R Z7506 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1209,Z5488,Z1209,Z1209⟩,⟨(R u39 Z2002 39),Z6536,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2839 u103 103),(R Z7675 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z370 16),Z4426,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u124 Z1452 124),Z5616,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2224,Z6807,Z2224,Z2224⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z601 76),Z4615,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u16 Z1625 16),Z5769,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7029,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3506⟩,⟨⟨(R u20 Z1000 20),Z4848,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1838,Z6164,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z7533,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z4889,Z1108,Z1108⟩,⟨Z1866,Z6288,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z7576 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z4023,Z263,Z263⟩,⟨Z1330,Z5523,Z1330,Z1330⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R u124 Z2975 124),Z7714,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4494,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1492 93),Z5661,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u76 Z2272 76),Z6836,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3233⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4703,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1733,Z5852,Z1733,Z1733⟩,⟨Z2435,Z7242,Z2435,Z2435⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z5434,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,(R Z6453 u88 88),Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z7615,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4328,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1369,Z5552,Z1369,Z1369⟩,⟨Z2159,Z6644,Z2159,Z2159⟩,⟨(R u124 Z3028 124),(R Z7753 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4531,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1531 93),Z5700,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2299 45),Z6853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3323⟩,⟨⟨(R u20 Z894 20),Z4807,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨(R u49 Z2505 49),Z7490,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5458,Z1193,Z1193⟩,⟨Z1973,(R (R Z6492 u88 88) u128 128),Z1973,Z1973⟩,⟨(R u120 Z2776 120),(R Z7646 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z356,Z4380,Z356,Z356⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨Z2197,Z6772,Z2197,Z2197⟩,⟨(R u124 Z3093 124),Z7797,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4571,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1583 93),Z5736,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2325 109),(R Z6880 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R Z986 u84 84),Z4831,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z6089,Z1826,Z1826⟩,⟨(R u49 Z2523 49),(R Z7510 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3885,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u20 Z1218 20),Z5494,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z2032 39),Z6545,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2878 120),(R (R Z7686 u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z376,Z4435,Z376,Z376⟩,⟨(R u29 Z1471 29),Z5623,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,Z3169⟩,⟨⟨(R u76 Z611 76),Z4651,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5781,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2363 109),Z7100,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3531⟩,⟨⟨(R u20 Z1004 20),Z4853,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1849,Z6192,Z1849,Z1849⟩,⟨Z2575,Z7542,Z2575,Z2575⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1009 20),Z4862,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1854,Z6212,Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z7548,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3995,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,Z6560,Z2041,Z2041⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7692,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4462,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1477 29),Z5638,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R Z6819 u88 88),Z2240,Z2240⟩,Z3183⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4668,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7139,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z4903,Z1118,Z1118⟩,⟨(R u109 Z1905 109),Z6409,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7587 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z275 78),Z4031,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6604,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),(R Z7729 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4508,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1500,Z5673,Z1500,Z1500⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6842,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 (R (R (R Z798 u12 12) u14 14) u15 15) 16),Z4729,(R u16 (R (R (R Z798 u12 12) u14 14) u15 15) 16),(R u16 (R (R (R Z798 u12 12) u14 14) u15 15) 16)⟩,⟨Z1749,Z5922,Z1749,Z1749⟩,⟨(R u16 Z2454 16),Z7285,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,Z5442,Z1161,Z1161⟩,⟨Z1956,(R Z6468 u88 88),Z1956,Z1956⟩,⟨(R Z2756 u56 56),(R Z7629 u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z321 u15 15),Z4347,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1383,Z5566,Z1383,Z1383⟩,⟨Z2176,Z6664,Z2176,Z2176⟩,⟨(R u124 Z3033 124),(R Z7767 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5711,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2310 45),(R Z6862 u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3335⟩,⟨⟨(R Z933 u84 84),Z4814,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1814 u103 103),Z6024,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),Z7498,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),Z5467,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1984 39),Z6508,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2804 39),(R (R Z7659 u88 88) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z363,Z4400,Z363,Z363⟩,⟨(R (R Z1436 u12 12) u60 60),Z5601,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2210,Z6797,Z2210,Z2210⟩,⟨(R u124 Z3102 124),Z7820,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4595,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1594 93),Z5745,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),(R Z6975 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3422⟩,⟨⟨(R u20 Z993 20),Z4838,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,Z6132,Z1831,Z1831⟩,⟨(R u49 Z2530 49),(R Z7521 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z4871,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z6249,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z7559,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5514,Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z6572,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),Z7698,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4470,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1483 29),Z5646,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R Z6823 u88 88),Z2247,Z2247⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4675,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5809,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7203 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,Z5422,Z1138,Z1138⟩,⟨Z1930,Z6424,Z1930,Z1930⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7598,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4047,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1354,Z5536,Z1354,Z1354⟩,⟨Z2140,Z6617,Z2140,Z2140⟩,⟨Z2999,Z7735,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z488 76),Z4516,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),Z5687,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u76 Z2283 76),Z6846,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3268⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,Z5980,Z1760,Z1760⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7342 u88 88) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,Z5448,Z1171,Z1171⟩,⟨Z1962,(R Z6477 u88 88),Z1962,Z1962⟩,⟨(R u120 Z2764 120),(R Z7636 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z332,Z4352,Z332,Z332⟩,⟨Z1402,Z5572,Z1402,Z1402⟩,⟨Z2183,Z6680,Z2183,Z2183⟩,⟨(R u124 Z3080 124),Z7776,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4550,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1557 29),Z5718,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z6866,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3355⟩,⟨⟨(R u20 Z942 20),Z4820,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,⟨(R u113 Z2515 113),(R Z7503 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,Z5476,Z1204,Z1204⟩,⟨(R u39 Z1998 39),(R Z6532 u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2818 120),(R Z7668 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4416,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u124 Z1446 124),Z5607,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2217,Z6803,Z2217,Z2217⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7846,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z595 76),Z4602,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u16 Z1620 16),Z5756,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2356 109),Z7016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3472⟩,⟨⟨(R u20 Z997 20),Z4843,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,Z6148,Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R Z7530 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z4884,Z1091,Z1091⟩,⟨Z1863,Z6268,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7571 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z5520,Z1327,Z1327⟩,⟨(R u120 Z2075 120),Z6584,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,Z7705,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5656,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6830,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3228⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4691,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R (R Z7237 u88 88) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z5430,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,(R Z6445 u128 128),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7611 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4319,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1359,Z5542,Z1359,Z1359⟩,⟨Z2156,Z6632,Z2156,Z2156⟩,⟨(R Z3021 u60 60),Z7742,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4527,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1528 93),Z5693,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 (R u76 Z2288 76) 124),Z6850,(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4803,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u49 Z2495 49),Z7377,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,Z5454,Z1187,Z1187⟩,⟨Z1969,(R Z6485 u88 88),Z1969,Z1969⟩,⟨(R u120 Z2773 120),(R Z7643 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4367,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,Z5586,Z1410,Z1410⟩,⟨Z2187,Z6729,Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R Z7790 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4563,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1580 93),Z5724,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2320 109),(R Z6873 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3375⟩,⟨⟨Z981,Z4826,Z981,Z981⟩,⟨Z1823,Z6080,Z1823,Z1823⟩,⟨(R u113 Z2519 113),(R Z7507 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u20 Z1212 20),Z5489,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z2003 39),Z6540,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2867 120),(R (R Z7677 u88 88) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4427,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5618,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨Z2229,Z6808,Z2229,Z2229⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z605 76),Z4616,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u16 Z1626 16),Z5772,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2360 109),(R Z7083 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3527⟩,⟨⟨(R u20 Z1001 20),Z4849,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1845,(R Z6185 u88 88),Z1845,Z1845⟩,⟨(R u113 Z2556 113),(R Z7538 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,Z4892,Z1111,Z1111⟩,⟨Z1868,(R Z6353 u88 88),Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R (R Z7577 u88 88) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4024,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1333,Z5525,Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z6596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),(R Z7717 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4495,Z459,Z459⟩,⟨(R u93 Z1493 93),Z5662,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R Z6838 u128 128),Z2273,Z2273⟩,Z3234⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4704,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨(R u16 Z2442 16),Z7243,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z5436,Z1148,Z1148⟩,⟨Z1948,(R Z6455 u88 88),Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z7617 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4335,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1370,Z5553,Z1370,Z1370⟩,⟨Z2160,(R Z6649 u128 128),Z2160,Z2160⟩,⟨(R u124 Z3029 124),(R Z7758 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4532,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5701,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2301 45),Z6854,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3324⟩,⟨⟨Z928,Z4808,Z928,Z928⟩,⟨Z1800,Z6012,Z1800,Z1800⟩,⟨(R u113 Z2506 113),Z7492,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),Z5459,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,Z6493,Z1974,Z1974⟩,⟨Z2778,(R (R Z7651 u88 88) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z358 16),Z4387,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1414,Z5596,Z1414,Z1414⟩,⟨Z2198,Z6793,Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R Z7802 u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4572,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z5737,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6882 u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3395⟩,⟨⟨Z988,Z4832,Z988,Z988⟩,⟨Z1827,Z6108,Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R (R Z7511 u88 88) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3677⟩⟩,⟨⟨⟨Z174,Z3886,Z174,Z174⟩,⟨Z1254,Z5497,Z1254,Z1254⟩,⟨(R u39 Z2034 39),Z6548,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7687 u88 88) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z380,Z4447,Z380,Z380⟩,⟨(R u29 Z1472 29),Z5624,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,Z6812,Z2236,Z2236⟩,Z3176⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4652,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5782,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7106 u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3533⟩,⟨⟨(R u20 Z1005 20),Z4854,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1850,Z6196,Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z7543,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z4863,Z1042,Z1042⟩,⟨Z1855,Z6224,Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R Z7551 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3999,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z6564,Z2043,Z2043⟩,⟨Z2893,Z7694,Z2893,Z2893⟩⟩,⟨⟨(R Z401 u80 80),Z4464,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1478 29),Z5641,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2242,(R Z6820 u88 88),Z2242,Z2242⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4671,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5801,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),Z7152,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,Z5418,Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z6412,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7588,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z276,Z4032,Z276,Z276⟩,⟨Z1348,Z5532,Z1348,Z1348⟩,⟨Z2133,Z6608,Z2133,Z2133⟩,⟨(R u124 Z2987 124),(R Z7731 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4511,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),Z5675,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2280 124),Z6843,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u16 (R (R (R Z799 u12 12) u14 14) u15 15) 16),Z4730,(R u16 (R (R (R Z799 u12 12) u14 14) u15 15) 16),(R u16 (R (R (R Z799 u12 12) u14 14) u15 15) 16)⟩,⟨Z1753,Z5960,Z1753,Z1753⟩,⟨(R u16 Z2455 16),(R Z7308 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5443,Z1167,Z1167⟩,⟨Z1957,(R Z6472 u88 88),Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R Z7631 u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u79 Z328 79),Z4348,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,Z5567,Z1388,Z1388⟩,⟨Z2177,Z6668,Z2177,Z2177⟩,⟨(R u124 Z3034 124),Z7769,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4547,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z6863,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z934,Z4815,Z934,Z934⟩,⟨Z1815,(R Z6028 u128 128),Z1815,Z1815⟩,⟨(R u113 Z2512 113),(R Z7500 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5468,Z1200,Z1200⟩,⟨(R u39 Z1987 39),Z6512,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),(R Z7660 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z364 16),Z4402,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u76 Z1442 76),Z5602,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2211,Z6798,Z2211,Z2211⟩,⟨(R (R u124 Z3103 124) u128 128),Z7825,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4596,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5746,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2334 45),(R Z6991 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3427⟩,⟨⟨(R u20 Z994 20),Z4839,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1832,Z6136,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z7522,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z4874,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z6252,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7565 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1309,Z5515,Z1309,Z1309⟩,⟨(R u120 Z2070 120),Z6573,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z7699,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4472,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,(R Z6826 u88 88),Z2253,Z2253⟩,Z3209⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4676,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5810,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z7207,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5424,Z1140,Z1140⟩,⟨Z1936,Z6428,Z1936,Z1936⟩,⟨(R u120 Z2666 120),Z7599,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u78 Z284 78),Z4048,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1355,Z5537,Z1355,Z1355⟩,⟨Z2150,Z6620,Z2150,Z2150⟩,⟨Z3011,Z7738,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z489 76),Z4519,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1507 29),Z5688,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z6847 u128 128),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3274⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,(R Z5984 u88 88),Z1761,Z1761⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7352 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,Z5449,Z1172,Z1172⟩,⟨Z1963,(R Z6480 u88 88),Z1963,Z1963⟩,⟨Z2769,(R Z7637 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z334 79),Z4363,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1406,Z5575,Z1406,Z1406⟩,⟨Z2184,Z6684,Z2184,Z2184⟩,⟨(R u124 Z3081 124),(R Z7781 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4551,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1564 29),Z5719,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z6867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨Z962,Z4821,Z962,Z962⟩,⟨Z1820,(R Z6056 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2516 113),(R Z7504 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),Z5479,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1999 39),Z6533,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2820 120),(R Z7669 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4419,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5611,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨Z2220,(R Z6805 u128 128),Z2220,Z2220⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7847 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z599 76),Z4603,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u16 Z1623 16),Z5759,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2357 109),Z7017,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R u20 Z998 20),Z4844,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z6152,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z7531,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z4887,Z1095,Z1095⟩,⟨Z1864,Z6272,Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z7572 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4015,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1328,Z5521,Z1328,Z1328⟩,⟨(R u120 Z2076 120),Z6588,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2970 u60 60),(R Z7711 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4487,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5657,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6832,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3229⟩,⟨⟨(R u79 Z767 79),Z4692,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7238,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),Z5432,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,(R Z6448 u128 128),Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z7612,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,Z4326,Z289,Z289⟩,⟨Z1360,Z5544,Z1360,Z1360⟩,⟨Z2157,Z6636,Z2157,Z2157⟩,⟨(R Z3023 u60 60),(R Z7747 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4528,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5696,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2297 45),Z6851,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4804,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),Z6000,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z7390,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3855,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z5455,Z1190,Z1190⟩,⟨Z1971,(R Z6488 u88 88),Z1971,Z1971⟩,⟨(R u120 Z2774 120),(R Z7644 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨Z2188,(R Z6730 u128 128),Z2188,Z2188⟩,⟨(R u124 Z3088 124),(R Z7793 u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4564,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1581 93),Z5732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z6876,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3376⟩,⟨⟨(R Z983 u84 84),Z4827,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z6084,Z1824,Z1824⟩,⟨(R u113 Z2520 113),(R Z7508 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3883,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1213 20),Z5492,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2030,Z6541,Z2030,Z2030⟩,⟨(R u120 Z2869 120),(R Z7680 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z372,Z4428,Z372,Z372⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5619,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z606 76),Z4619,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1628,Z5774,Z1628,Z1628⟩,⟨(R u109 Z2361 109),Z7087,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528⟩,⟨⟨(R u20 Z1002 20),Z4850,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1847,(R Z6187 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z7539,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z4893,Z1114,Z1114⟩,⟨Z1869,(R Z6356 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z7578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4025,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R Z6597 u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),(R Z7722 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z469,Z4496,Z469,Z469⟩,⟨(R u93 Z1495 93),Z5665,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2274 124),Z6839,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3235⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4706,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1735,Z5856,Z1735,Z1735⟩,⟨(R u16 Z2445 16),(R Z7247 u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z5437,Z1154,Z1154⟩,⟨Z1949,(R Z6456 u88 88),Z1949,Z1949⟩,⟨Z2731,Z7620,Z2731,Z2731⟩⟩,⟨⟨Z296,Z4336,Z296,Z296⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨Z2161,(R Z6652 u128 128),Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z7761,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u78 Z502 78),Z4534,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1533 93),Z5707,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2305 45),(R Z6855 u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3326⟩,⟨⟨(R Z930 u84 84),Z4811,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1811,Z6016,Z1811,Z1811⟩,⟨(R u113 Z2507 113),Z7493,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),Z5462,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z6496,Z1975,Z1975⟩,⟨Z2785,(R Z7652 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z359,Z4395,Z359,Z359⟩,⟨(R u20 Z1415 20),Z5597,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2199,(R Z6794 u88 88),Z2199,Z2199⟩,⟨(R u124 Z3098 124),(R Z7807 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4584,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5738,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩,Z3413⟩,⟨⟨(R u20 Z990 20),Z4833,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z7514,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3990,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),Z6552,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7688,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,Z4450,Z383,Z383⟩,⟨(R u29 Z1473 29),Z5633,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z6815,Z2237,Z2237⟩,Z3180⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4655,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5788,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7111 u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3534⟩,⟨⟨(R u20 Z1006 20),Z4857,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1851,Z6200,Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z7544,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27216 ok27216)
