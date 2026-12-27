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
private def s18942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85768349941788) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 138005219033176) (lf 125905424130181) (lf 125905424130181)) (lf 1663051) (lf 3359007)) (node (node (lf 92919001325703) (lf 819749694476828716) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567594819598) (lf 6789068429939049660430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 65426915254343) (lf 3490135)) (node (node (lf 46731190509587) (lf 112156629106752) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 101162049732664) (lf 35737953558569) (lf 35737953558569)) (lf 1040479) (lf 89620667432988)) (node (node (lf 48932092846089) (lf 1130538755930636302) (lf 48932092846089) (lf 48932092846089)) (lf 8523341855) (lf 68727329415253) (lf 117658683703382))) (node (node (node (lf 1597579) (lf 783713200876404766) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 7305649318299359805448) (lf 100617059360903) (lf 100617059360903)) (lf 120960038027460) (lf 3506477)) (node (node (lf 11476770955) (lf 819750793988456494) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1107963581578215438) (lf 1482805) (lf 1482805)) (lf 1108007568553853078) (lf 3514795)) (node (node (lf 117110136316053) (lf 954875279644983372) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973658265) (lf 1107994367904022598) (lf 101716973658265) (lf 101716973658265)) (lf 1876069) (lf 92369916264488)) (node (node (lf 1269899) (lf 137998776467478) (lf 1269899) (lf 1269899)) (lf 97926681079912863791333380) (lf 16577880247) (lf 7895963151853741735960))) (node (node (node (lf 10000375941) (lf 954849988864278558) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 74773770731528) (lf 57727112224777) (lf 57727112224777)) (lf 663625) (lf 3277113)) (node (node (lf 918828891447050372) (lf 819754094670823476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 828744800177422358) (lf 134702591025301) (lf 134702591025301)) (lf 1827037) (lf 3309941)) (node (node (lf 87421443301511) (lf 1130494775062216712) (lf 87421443301511) (lf 87421443301511)) (lf 2056381) (lf 7986864231) (lf 107214464090164)) (node (node (lf 86441664369572064459407374) (lf 1130537658029604902) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 98531217821732469624815622) (lf 14020088513050675347516) (lf 918817891968090136))) (node (node (node (lf 4765048839) (lf 92367298756648) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 828739304632549388) (lf 1417261) (lf 1417261)) (lf 102762089264516544363790356) (lf 3260743)) (node (node (lf 5435940877) (lf 100063880151094) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 90167336108068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820749) (lf 3383707)) (node (node (lf 31337759301653) (lf 1130511268005314572) (lf 31337759301653) (lf 31337759301653)) (lf 8389107757) (lf 137454725709994) (lf 13087014976)) (node (node (lf 794649) (lf 138001863524420) (lf 794649) (lf 794649)) (lf 57729259986953) (lf 3178761) (lf 711654507326717980)))) (node (node (node (node (lf 548871) (lf 7822338307344378200092) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 138005219033192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13758980235) (lf 3490079)) (node (node (lf 110512261111941) (lf 900814488306450476) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226767) (lf 6789140487533087719438) (lf 12819226767) (lf 12819226767)) (lf 65426780905495) (lf 3342681)) (node (node (lf 83418980732527781374738436) (lf 116554675683392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 1107986671322398776) (lf 35737953542169) (lf 35737953542169)) (lf 6510288977) (lf 810734798842003486)) (node (node (lf 101715094446217) (lf 137998642053140) (lf 101715094446217) (lf 101715094446217)) (lf 1441187619047702584) (lf 13724904574675183108148) (lf 8322285635))) (node (node (node (lf 1409359877) (lf 819741997895434270) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7305658325498614562824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449747531) (lf 3457327)) (node (node (lf 1155085) (lf 918829986595995694) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1098956382189502478) (lf 64324987412501) (lf 64324987412501)) (lf 53332287348809) (lf 3309923)) (node (node (lf 7822230218758660702340) (lf 963886874932985940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 134148203937872) (lf 499763) (lf 499763)) (lf 7047258149) (lf 94568939520044)) (node (node (lf 85837127663780156267462668) (lf 90165322481691) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 112713432342661) (lf 1112522164304265398) (lf 7822194189957278826520))) (node (node (node (lf 13221666949) (lf 86869875097630) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 675616915288408076) (lf 11342766217) (lf 11342766217)) (lf 1728595) (lf 3350935)) (node (node (lf 3154370575) (lf 98964368523316) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 6789149506826970382372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827027) (lf 3309943)) (node (node (lf 118207768879239) (lf 137997836746760) (lf 118207768879239) (lf 118207768879239)) (lf 1466539) (lf 6912794663) (lf 100062001127478)) (node (node (lf 999886538786652302) (lf 138001057972280) (lf 999886538786652302) (lf 999886538786652302)) (lf 1035937878814244998) (lf 14093884496544902529118) (lf 83571205734424))) (node (node (node (lf 13355786375) (lf 7896107275837910876200) (lf 13355786375) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 891789697402585100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 117112149942421) (lf 3490125)) (node (node (lf 106505) (lf 918834387863830582) (lf 106505) (lf 106505)) (node (lf 135802102669463) (lf 828753596270444582) (lf 135802102669463) (lf 135802102669463)) (lf 6241755165) (lf 3506559)) (node (node (lf 5972893719) (lf 137998105411596) (lf 5972893719) (lf 5972893719)) (lf 12684992669) (lf 13429720636300764741676) (lf 10939777088)) (node (node (lf 1351843) (lf 138001997692998) (lf 1351843) (lf 1351843)) (lf 48933166948361) (lf 3375377) (lf 774704902110019612)))) (node (node (node (node (lf 1204357) (lf 963856088607408156) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1130538762775740532) (lf 1368103) (lf 1368103)) (lf 59928820162573) (lf 3211559)) (node (node (lf 900812293645844612) (lf 94566456229932) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417385) (lf 6789149494732342476814) (lf 1417385) (lf 1417385)) (lf 103367511432038389123694614) (lf 3473755)) (node (node (lf 117108257235091) (lf 117656066375744) (lf 117108257235091) (lf 117108257235091)) (node (lf 11511056563710617518104) (lf 891820485338775620) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 827459) (lf 900806791725080606)) (node (node (lf 101165338640520) (lf 1130537656821645332) (lf 101165338640520) (lf 101165338640520)) (lf 680003) (lf 16443547829) (lf 5829873772398985314328))) (node (node (node (lf 4630618117) (lf 954849988058808350) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 828737105206640648) (lf 31338833174565) (lf 31338833174565)) (lf 7449698375) (lf 3424565)) (node (node (lf 95118293049483) (lf 95665833639982) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 891794095449096212) (lf 64324987297813) (lf 64324987297813)) (lf 53332287332377) (lf 3260777)) (node (node (lf 47832447049751) (lf 117656066457686) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 135247849947216) (lf 516123) (lf 516123)) (lf 16443547845) (lf 95663954616366)) (node (node (lf 121508719730829) (lf 1130504672680280102) (lf 121508719730829) (lf 121508719730829)) (lf 7822338331541218279556) (lf 2007225) (lf 783709902341521432))) (node (node (node (lf 1543577607) (lf 783718698434543656) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 738667310608580620) (lf 12416524425) (lf 12416524425)) (lf 14295916691) (lf 3547567)) (node (node (lf 96217938911371) (lf 918833288486420532) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 828752496758816804) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 3219847)) (node (node (lf 100615985488007) (lf 137997836992520) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150015983770) (lf 1621353597059760200) (lf 112163272884288)) (node (node (lf 253981) (lf 138001058218040) (lf 253981) (lf 253981)) (lf 44535120453701) (lf 3162371) (lf 900803494800850968))) (node (node (node (lf 11208417415) (lf 963862685677174824) (lf 11208417415) (lf 11208417415)) (node (lf 12684992653) (lf 1107962482066587660) (lf 12684992653) (lf 12684992653)) (lf 990909030104334484) (lf 3457359)) (node (node (lf 1225023080049508360) (lf 963870382258569270) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925158) (lf 891803991053746214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738461) (lf 107212584779800)) (node (node (lf 3825410069) (lf 1130494775464869902) (lf 3825410069) (lf 3825410069)) (lf 4362592303) (lf 69826438291503) (lf 109964249792584)) (node (node (lf 1351717) (lf 16845176912) (lf 1351717) (lf 1351717)) (lf 57729796874249) (lf 3277077) (lf 810733699129049116)))) (node (node (node (node (lf 1204359) (lf 756691605259616286) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6124994647185017716744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 100344827939109294114947084) (lf 3375405)) (node (node (lf 1138699) (lf 94566322274348) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 828740403741523982) (lf 12282405043) (lf 12282405043)) (lf 1108007568553951430) (lf 3375457)) (node (node (lf 99516339658901) (lf 8456732736) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 1107993268392394820) (lf 12416639157) (lf 12416639157)) (lf 1990885) (lf 107212987695134)) (node (node (lf 221203) (lf 1130511268676403222) (lf 221203) (lf 221203)) (lf 1613893) (lf 69826975260759) (lf 702645111196188696))) (node (node (node (lf 9463472261) (lf 86869874835486) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 891787500392595464) (lf 57728185999399) (lf 57728185999399)) (lf 12322920488879407022094) (lf 3424567)) (node (node (lf 112710479093893) (lf 954858784957300782) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025196665124454420) (lf 1107966880113328148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 761883) (lf 3244397)) (node (node (lf 84023517546408279848181766) (lf 1130480481410842632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564861) (lf 135247849947240) (lf 1564861) (lf 1564861)) (lf 7449944167) (lf 107214463828020)) (node (node (lf 990895282651873420) (lf 137999850078246) (lf 990895282651873420) (lf 990895282651873420)) (lf 1630279) (lf 1040507) (lf 810731504266543128))) (node (node (node (lf 2617368583) (lf 819747497601056808) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 7305739392490930634764) (lf 11611234443) (lf 11611234443)) (lf 48933972254741) (lf 3260741)) (node (node (lf 95667109314694) (lf 98964503003188) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 891802891542118436) (lf 65424767508503) (lf 65424767508503)) (lf 6510321749) (lf 3441021)) (node (node (lf 7896026202252887867526) (lf 1130494775330652172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389140541) (lf 1621353597059530792) (lf 117660831105088)) (node (node (lf 237593) (lf 138001863278660) (lf 237593) (lf 237593)) (lf 48933703852103) (lf 3318163) (lf 954846690329395224))) (node (node (node (lf 2751668233) (lf 810742495222071340) (lf 2751668233) (lf 2751668233)) (node (lf 61026049777679) (lf 1098955282677694476) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269653250196) (lf 3424597)) (node (node (lf 12013707411) (lf 954873077803057216) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1107976775717978150) (lf 1515577) (lf 1515577)) (lf 8523620447) (lf 85766202220572)) (node (node (lf 48932092846101) (lf 137998239596558) (lf 48932092846101) (lf 48932092846101)) (lf 4228309023) (lf 111830139851395719213236274) (lf 963886881576763476)) (node (node (lf 88255274414891845003001860) (lf 16845176920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 110514207752328) (lf 3375389) (lf 900805692213428252))))) (node (node (node (node (node (lf 155653) (lf 85770228989980) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 16845209704) (lf 99517413499013) (lf 99517413499013)) (lf 630859) (lf 3408159)) (node (node (lf 110511187370119) (lf 7822239236948668891180) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452175) (lf 666610815545278478) (lf 11745452175) (lf 11745452175)) (lf 48934106488855) (lf 3178841)) (node (node (lf 46732801155093) (lf 112158508154944) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 101162318168120) (lf 35737953558553) (lf 35737953558553)) (lf 778271) (lf 85768349966364)) (node (node (lf 84122774184073) (lf 1130494775867523092) (lf 84122774184073) (lf 84122774184073)) (lf 12819292335) (lf 68727329300565) (lf 117654187327555))) (node (node (node (lf 7158066364012550996100) (lf 783713203023888414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 738665111048454152) (lf 127005875364007) (lf 127005875364007)) (lf 990904631520952460) (lf 3522861)) (node (node (lf 13624254603) (lf 819750796135940142) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 78072708268046) (lf 31339638579237) (lf 31339638579237)) (lf 53332287348821) (lf 3195235)) (node (node (lf 99516339626117) (lf 963882476886474828) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622761) (lf 6980042832) (lf 12416622761) (lf 12416622761)) (lf 7315726437) (lf 107213658783784)) (node (node (lf 1946329101) (lf 137998776516630) (lf 1946329101) (lf 1946329101)) (lf 97926681115941660810297348) (lf 16577781975) (lf 756688306724732952))) (node (node (node (lf 11074117765) (lf 954849990743326750) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 1107960283043561480) (lf 57728185999369) (lf 57728185999369)) (lf 794705) (lf 3359035)) (node (node (lf 918828892453707914) (lf 918833285130879028) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 891795194960723990) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3162487)) (node (node (lf 100615985504407) (lf 1130504670667014152) (lf 100615985504407) (lf 100615985504407)) (lf 1564851) (lf 7449927719) (lf 100066497396790)) (node (node (lf 105014031999119) (lf 1130538757541249062) (lf 105014031999119) (lf 105014031999119)) (lf 118210990497927) (lf 14020088513050675216444) (lf 954846689523925016))) (node (node (node (lf 9597689991) (lf 92367432974376) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 9002839847275296391180) (lf 59926403964965) (lf 59926403964965)) (lf 102762974726248130400632852) (lf 3293511)) (node (node (lf 122889) (lf 100064014368822) (lf 122889) (lf 122889)) (node (lf 93696104730988573316399126) (lf 1098968476817162276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8389369941) (lf 3408255)) (node (node (lf 48929945346069) (lf 1130512367516958732) (lf 48929945346069) (lf 48929945346069)) (lf 8389107741) (lf 68726792429613) (lf 10939760704)) (node (node (lf 794689) (lf 1130538759554515012) (lf 794689) (lf 794689)) (lf 48933703852101) (lf 3211529) (lf 711654509474201628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820092333621276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 16845226092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 3522847)) (node (node (lf 110512261243017) (lf 954857684640202796) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780147877691534) (lf 738668409583337486) (lf 855780147877691534) (lf 855780147877691534)) (lf 103367511432038939215151174) (lf 3359067)) (node (node (lf 83418980840614172431630340) (lf 116556554731584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 1107986671322628152) (lf 31339638497305) (lf 31339638497305)) (lf 12986944728738600517712) (lf 89620801388574)) (node (node (lf 828746454143238280) (lf 137998642118676) (lf 828746454143238280) (lf 828746454143238280)) (lf 565315) (lf 16443662549) (lf 13087244384))) (node (node (node (lf 2483101701) (lf 819742000042917918) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 747672310303211528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7449747527) (lf 3522863)) (node (node (lf 3020136461) (lf 954858784151830574) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 738671708118220820) (lf 31339638464533) (lf 31339638464533)) (lf 53332287348761) (lf 3178857)) (node (node (lf 7822230220957683957892) (lf 116556554829908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 7248609360) (lf 499755) (lf 499755)) (lf 7852630117) (lf 94564442988588)) (node (node (lf 103914386137229) (lf 90170356006948) (lf 103914386137229) (lf 103914386137229)) (lf 117111478853765) (lf 2023669) (lf 774702705234247704))) (node (node (node (lf 13221798021) (lf 774711499179786280) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 675616915825278988) (lf 101716168335497) (lf 101716168335497)) (lf 5839167571) (lf 3375425)) (node (node (lf 253967) (lf 98964502741044) (lf 253967) (lf 253967)) (node (lf 9002839869819446395028) (lf 747687703466000420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827019) (lf 3342711)) (node (node (lf 118209782161559) (lf 137997836812296) (lf 118209782161559) (lf 118209782161559)) (lf 2056371) (lf 16577781959) (lf 107214598307894)) (node (node (lf 999903581552459926) (lf 138001058037816) (lf 999903581552459926) (lf 999903581552459926)) (lf 8486466154191170060422) (lf 14093884496544902398014) (lf 83571339952152))) (node (node (node (lf 10134610055) (lf 900812292772921384) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 891789697939456012) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 134705007206597) (lf 3539277)) (node (node (lf 5435924489) (lf 918834387998048310) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418967) (lf 828753596807315494) (lf 135801968418967) (lf 135801968418967)) (lf 8389369885) (lf 3539327)) (node (node (lf 31337759301641) (lf 137998105427980) (lf 31337759301641) (lf 31337759301641)) (lf 103915929829532) (lf 8523735147) (lf 8456265792)) (node (node (lf 1368227) (lf 138001997725766) (lf 1368227) (lf 1368227)) (lf 57729259970569) (lf 3457297) (lf 774704904257503260)))) (node (node (node (node (lf 1335429) (lf 85770229252124) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 6124949611188743929864) (lf 30239724216359) (lf 30239724216359)) (lf 59928551661581) (lf 3260711)) (node (node (lf 7379454317793297612932) (lf 954857685445673004) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11678351528) (lf 747675609374965774) (lf 11678351528) (lf 11678351528)) (lf 118211661586583) (lf 3490139)) (node (node (lf 99516339626131) (lf 117656200593472) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710483300376) (lf 107758045757508) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 942183) (lf 918821190502998046)) (node (node (lf 101165338624136) (lf 1130538756333289492) (lf 101165338624136) (lf 101165338624136)) (lf 1614019) (lf 16443416757) (lf 702645109048705048))) (node (node (node (lf 2483200005) (lf 963857187447767070) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 882780299124572168) (lf 22542605918217) (lf 22542605918217)) (lf 7449665551) (lf 3522869)) (node (node (lf 112710479093899) (lf 95665967857710) (lf 112710479093899) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 81369766690836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12691760790363645214744) (lf 3309929)) (node (node (lf 84022336846697872777953286) (lf 117656200675414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 134148204118096) (lf 417835) (lf 417835)) (lf 16443547813) (lf 819754099167117364)) (node (node (lf 846763051944411276) (lf 1130511269750145062) (lf 846763051944411276) (lf 846763051944411276)) (lf 8412634141899923931268) (lf 16510779576) (lf 783709904489005080))) (node (node (node (lf 2617319431) (lf 7379508369780556333096) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 6789149493632830849036) (lf 828755251310133384) (lf 828755251310133384)) (lf 14430134419) (lf 3178821)) (node (node (lf 96217938911367) (lf 954862085371232308) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 828752497295687716) (lf 31339772796967) (lf 31339772796967)) (lf 2056395) (lf 3375485)) (node (node (lf 118208171532423) (lf 1130537656016338952) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 1621353597059760168) (lf 116553870237760)) (node (node (lf 253977) (lf 1130537659237564472) (lf 253977) (lf 253977)) (lf 48933166964805) (lf 3187075) (lf 7822338305145354944536))) (node (node (node (lf 13355901063) (lf 92367433236520) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 76972793987084) (lf 846771849111306380) (lf 846771849111306380)) (lf 1098999269653364884) (lf 3539279)) (node (node (lf 1543675923) (lf 100063880413238) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 91265371340838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 89620398997528)) (node (node (lf 5972893717) (lf 1130504671069667342) (lf 5972893717) (lf 5972893717)) (lf 4362592287) (lf 8523735087) (lf 954875276826345539)) (node (node (lf 29140078370853) (lf 16845209680) (lf 29140078370853) (lf 29140078370853)) (lf 57730333745161) (lf 3162391) (lf 810733701276532764)))) (node (node (node (node (lf 1335431) (lf 774706001621647390) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 7305586267904576503816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 100344827939107644646129676) (lf 3391789)) (node (node (lf 2885804043) (lf 94566456492076) (lf 2885804043) (lf 2885804043)) (node (lf 12148170899) (lf 828740404144177166) (lf 12148170899) (lf 12148170899)) (lf 999917328870719638) (lf 3408225)) (node (node (lf 117108525703317) (lf 109959619280968) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107875993) (lf 108857557385286) (lf 101717107875993) (lf 101717107875993)) (lf 1990887) (lf 810740302842593320)) (node (node (lf 1286299) (lf 1130512368188047382) (lf 1286299) (lf 1286299)) (lf 46734412161093) (lf 69826975031351) (lf 711652308303462424))) (node (node (node (lf 10000343173) (lf 7896107270340352737310) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 74772696924168) (lf 57727112241161) (lf 57727112241161)) (lf 6510223437) (lf 3506487)) (node (node (lf 112711552966797) (lf 963865984212058158) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 738672807629848598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 778267) (lf 3285391)) (node (node (lf 87421443301523) (lf 1130481580922486792) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 1108019656671527020) (lf 1548467) (lf 1548467)) (lf 7986815079) (lf 918833285130903604)) (node (node (lf 8117414155484147122316) (lf 137999850209318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5839069255) (lf 1007731) (lf 819738699360550936))) (node (node (node (lf 4764852231) (lf 918826688061112360) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 828739302619283468) (lf 15772000427) (lf 15772000427)) (lf 64327403610133) (lf 3293509)) (node (node (lf 95668115988618) (lf 98964503232564) (lf 95668115988618) (lf 95668115988618)) (node (lf 30239992635415) (lf 90165859713060) (lf 30239992635415) (lf 30239992635415)) (lf 6510321741) (lf 3473789)) (node (node (lf 7896026205551422750854) (lf 828739301008433164) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094074925) (lf 1621353596925313064) (lf 6442975267)) (node (node (lf 532509) (lf 138001863344196) (lf 532509) (lf 532509)) (lf 57729796874311) (lf 3449251) (lf 963853889584152600))) (node (node (node (lf 4899151881) (lf 7822230229749414133804) (lf 4899151881) (lf 4899151881)) (node (lf 11142112669538808283150) (lf 76973062553612) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1761367) (lf 3539285)) (node (node (lf 14161207443) (lf 109957605818432) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 882806687403638840) (lf 35737953558581) (lf 35737953558581)) (lf 778327) (lf 89620667170844)) (node (node (lf 3825410057) (lf 137998239629326) (lf 3825410057) (lf 3825410057)) (lf 8523341879) (lf 16443662547) (lf 116559172075604)) (node (node (lf 99517413531813) (lf 16845209688) (lf 99517413531813) (lf 99517413531813)) (lf 110514207752328) (lf 3391773) (lf 918820090991345692))))) (node (node (node (node (node (lf 286725) (lf 85770363207708) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 16845226088) (lf 125906229502117) (lf 125906229502117)) (lf 614411) (lf 3440927)) (node (node (lf 110512261111943) (lf 819749696624312364) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 666610816082149390) (lf 12819226791) (lf 12819226791)) (lf 65426915254295) (lf 3211609)) (node (node (lf 46731190509573) (lf 112158642372672) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 101162452385848) (lf 31339772715033) (lf 31339772715033)) (lf 8523603999) (lf 107212853477404)) (node (node (lf 101715094462613) (lf 1130504671472320532) (lf 101715094462613) (lf 101715094462613)) (lf 12819292319) (lf 68727329300533) (lf 117660831187030))) (node (node (node (lf 1089541) (lf 810734798640676894) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 738665112659066888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 120960038027404) (lf 3359023)) (node (node (lf 13624270987) (lf 819750798014988334) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 1107963581578280974) (lf 64325255864371) (lf 64325255864371)) (lf 48934106603593) (lf 3228003)) (node (node (lf 117108525670533) (lf 112158508318796) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 7248478288) (lf 12416622745) (lf 12416622745)) (lf 7852597349) (lf 94568939257900)) (node (node (lf 4093878293) (lf 1130537656955863062) (lf 4093878293) (lf 4093878293)) (lf 117111747322053) (lf 16577781943) (lf 6641602569237720039448))) (node (node (node (lf 13221601413) (lf 963857188119035934) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 666609716033650700) (lf 11342766245) (lf 11342766245)) (lf 6510223437) (lf 3391803)) (node (node (lf 918828892453707908) (lf 963869282075672628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 82470352060438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 3252619)) (node (node (lf 118208171548823) (lf 1130511267736879112) (lf 118208171548823) (lf 118208171548823)) (lf 1564843) (lf 7986798663) (lf 107214598045750)) (node (node (lf 122606218043535) (lf 1130511270958104632) (lf 122606218043535) (lf 122606218043535)) (lf 1035945575462789314) (lf 14020088513050138345532) (lf 963853888912883736))) (node (node (node (lf 10134560903) (lf 7527172394363048755240) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7305793435686459179020) (lf 59926403915789) (lf 59926403915789)) (lf 102762974726246480931749908) (lf 3391821)) (node (node (lf 5435940873) (lf 7822338321638029361206) (lf 5435940873) (lf 5435940873)) (node (lf 101717107859607) (lf 1107975676206120996) (lf 101717107859607) (lf 101717107859607)) (lf 6241820701) (lf 3441023)) (node (node (lf 1677910025) (lf 137998105182220) (lf 1677910025) (lf 1677910025)) (lf 12685058221) (lf 68726792233005) (lf 8322048064)) (node (node (lf 303139) (lf 138001997496390) (lf 303139) (lf 303139)) (lf 57729796874309) (lf 3293449) (lf 756690503600504860)))) (node (node (node (node (lf 1106053) (lf 954848889352650780) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 138005084799084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 59928820162629) (lf 3195173)) (node (node (lf 756688309476966532) (lf 963864884029161516) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433773) (lf 738668410120208398) (lf 1433773) (lf 1433773)) (lf 103367511432038939215151126) (lf 3391835)) (node (node (lf 86321931657363) (lf 116556688949312) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953443865) (lf 891820483728162884) (lf 35737953443865) (lf 35737953443865)) (lf 843877) (lf 86865915412510)) (node (node (lf 84122707067016) (lf 137998642249748) (lf 84122707067016) (lf 84122707067016)) (lf 581699) (lf 16443662517) (lf 10939777120))) (node (node (node (lf 4630585349) (lf 900806791725056030) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 747672310840082440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436399631) (lf 3375413)) (node (node (lf 5167620109) (lf 963865983540789294) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864357) (lf 747678907372978196) (lf 64325255864357) (lf 64325255864357)) (lf 48934106505241) (lf 3211625)) (node (node (lf 1237015) (lf 116556689047636) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 134148204068944) (lf 516147) (lf 516147)) (lf 7315693637) (lf 95668450885678)) (node (node (lf 121506572181645) (lf 90168208523300) (lf 121506572181645) (lf 121506572181645)) (lf 125908377247941) (lf 16577896633) (lf 774702707113295896))) (node (node (node (lf 1105927) (lf 7379472340983537303592) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 6789140486433576091660) (lf 12416524453) (lf 12416524453)) (lf 7718232147) (lf 3408193)) (node (node (lf 385039) (lf 7822338320538517733428) (lf 385039) (lf 385039)) (node (lf 9002857884217955877012) (lf 747687705076613156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2056415) (lf 3449251)) (node (node (lf 100615985488019) (lf 137997836943368) (lf 100615985488019) (lf 100615985488019)) (lf 1400987) (lf 16577781927) (lf 109955995164736)) (node (node (lf 999903581552459918) (lf 138001058168888) (lf 999903581552459918) (lf 999903581552459918)) (lf 1035945575395639430) (lf 14093884496544365527102) (lf 7822320290746845429784))) (node (node (node (lf 11208351879) (lf 7822338313941447966760) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 76971720179724) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 134704470204565) (lf 3359055)) (node (node (lf 663565) (lf 954863183003811894) (lf 663565) (lf 663565)) (node (lf 135801968320663) (lf 828753597881057318) (lf 135801968320663) (lf 135801968320663)) (lf 14832804045) (lf 89620398735384)) (node (node (lf 48929945346057) (lf 1130537656284774412) (lf 48929945346057) (lf 48929945346057)) (lf 1564735) (lf 69826438324271) (lf 13087260736)) (node (node (lf 1400995) (lf 138001997742150) (lf 1400995) (lf 1400995)) (lf 57730333810761) (lf 3522835) (lf 783712101364776988)))) (node (node (node (node (lf 1597573) (lf 85770363469852) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 6124958618387998687240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 100344827939109294114947140) (lf 3309863)) (node (node (lf 900812294652502150) (lf 954857687458938924) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 9002758783581515202574) (lf 1466419) (lf 1466419)) (lf 122609976533143) (lf 3539291)) (node (node (lf 117108525670547) (lf 8322285632) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974313) (lf 107759119499332) (lf 101717107974313) (lf 101717107974313)) (lf 106994141370981130044981282) (lf 89620801650718)) (node (node (lf 237595) (lf 1130494776001740822) (lf 237595) (lf 237595)) (lf 1630403) (lf 1103514964915290292) (lf 7379400274593406222360))) (node (node (node (lf 4630683653) (lf 86867861569566) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 882780299661443080) (lf 57727112241189) (lf 57727112241189)) (lf 12322848423588385046542) (lf 3359031)) (node (node (lf 112711552835723) (lf 7896107279136445759534) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 81370840432660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12691792317210438467608) (lf 3342697)) (node (node (lf 84023517438318590189256710) (lf 8456732768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 352283) (lf 135247849963600) (lf 352283) (lf 352283)) (lf 15369543845) (lf 98966985769012)) (node (node (lf 990878240020267148) (lf 1130512369261789222) (lf 990878240020267148) (lf 990878240020267148)) (lf 8412670170696942895236) (lf 2056315) (lf 810731500105793560))) (node (node (node (lf 4764803079) (lf 810740298346299432) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 747674509326467084) (lf 3154485291) (lf 3154485291)) (lf 1744981) (lf 3195205)) (node (node (lf 783713206178758790) (lf 963869282746941492) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 828752498369429540) (lf 31339772698647) (lf 31339772698647)) (lf 9224371956932425629850) (lf 3391869)) (node (node (lf 118209782210711) (lf 1130538755527983112) (lf 118209782210711) (lf 118209782210711)) (lf 4362575925) (lf 13282128667113555558440) (lf 116561319460928)) (node (node (lf 532511) (lf 1130538758749208632) (lf 532511) (lf 532511)) (lf 57729259987013) (lf 3285391) (lf 918817893310365720))) (node (node (node (lf 13356032135) (lf 783720897457799212) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 76973062422540) (lf 1433647) (lf 1433647)) (lf 1098995421161226388) (lf 3375445)) (node (node (lf 82814444134824463330082835) (lf 100064014630966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076626847213796245654) (lf 91266445082662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338135) (lf 83569326710808)) (node (node (lf 31337759285257) (lf 1130511268139532302) (lf 31337759285257) (lf 31337759285257)) (lf 8523358271) (lf 7986913395) (lf 112161125564492)) (node (node (lf 88255274414894044227608610) (lf 16845226064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 110514274869385) (lf 3277079) (lf 819740898383806492)))) (node (node (node (node (lf 1204363) (lf 7822194193255813709854) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 6125057697579801018376) (lf 100617059377319) (lf 100617059377319)) (lf 112713566560397) (lf 3440941)) (node (node (lf 5033287691) (lf 810743594733699118) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 891790797451083790) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951382) (lf 3473761)) (node (node (lf 99516071190661) (lf 954875277631717452) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639145) (lf 108858631127110) (lf 12416639145) (lf 12416639145)) (lf 1892515) (lf 819747502097350696)) (node (node (lf 1302683) (lf 137998776270870) (lf 1302683) (lf 1302683)) (lf 55531042086981) (lf 13798700558169410289718) (lf 711652310450946072))) (node (node (node (lf 11074084997) (lf 900806793335734302) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 74773770665992) (lf 31338833158153) (lf 31338833158153)) (lf 663629) (lf 3178809)) (node (node (lf 774704907278172292) (lf 95665833902126) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 7305658333195195957270) (lf 101716973625493) (lf 101716973625493)) (lf 614427) (lf 3482023)) (node (node (lf 100615582834835) (lf 1130484879457419272) (lf 100615582834835) (lf 100615582834835)) (lf 1548459) (lf 7047274567) (lf 98966986031156)) (node (node (lf 1302559) (lf 137999850242086) (lf 1302559) (lf 1302559)) (lf 6912925767) (lf 2056435) (lf 819738701508034584))) (node (node (node (lf 2617434119) (lf 963862685005905960) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 828739303156154380) (lf 11745452171) (lf 11745452171)) (lf 64327135043605) (lf 3342661)) (node (node (lf 95668115988614) (lf 918834384642506806) (lf 95668115988614) (lf 95668115988614)) (node (lf 34638307581975) (lf 90166933454884) (lf 34638307581975) (lf 34638307581975)) (lf 8389402717) (lf 3506557)) (node (node (lf 1253401) (lf 828739305504964620) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 7449976939) (lf 10939531328)) (node (node (lf 794653) (lf 138001863475268) (lf 794653) (lf 794653)) (lf 57730333745223) (lf 3482023) (lf 83571205996568))) (node (node (node (lf 4899282953) (lf 810742497369554988) (lf 4899282953) (lf 4899282953)) (node (lf 11142328842320922066958) (lf 1098955282677858316) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 48934106587159) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 954875276826345536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 891813886658396216) (lf 31339772813353) (lf 31339772813353)) (lf 8523604055) (lf 85766403784732)) (node (node (lf 5972893705) (lf 85221681512462) (lf 5972893705) (lf 5972893705)) (lf 4228243487) (lf 16577880275) (lf 116554675683395)) (node (node (lf 99517145063557) (lf 16845226072) (lf 99517145063557) (lf 99517145063557)) (lf 13490503816) (lf 3440925) (lf 954848888547180572))))) (node (node (node (node (node (lf 155655) (lf 900805693824106524) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 138005084799080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15772262603) (lf 3473695)) (node (node (lf 110511187370117) (lf 819749698503360556) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 675618014800035854) (lf 11745419407) (lf 11745419407)) (lf 65426781003799) (lf 3277145)) (node (node (lf 46732801187861) (lf 963886874261880896) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 1098979471933440056) (lf 35737953542185) (lf 35737953542185)) (lf 14967038111) (lf 774706001822973982)) (node (node (lf 101715094462601) (lf 1130512368053829652) (lf 101715094462601) (lf 101715094462601)) (lf 12819226783) (lf 68727329169461) (lf 10939760736))) (node (node (node (lf 872488965) (lf 810734800788160542) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 6789149491433807593480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 990904631520952460) (lf 3408175)) (node (node (lf 7453250302387237781643) (lf 819750798149206062) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1107963581578444814) (lf 29140480991253) (lf 29140480991253)) (lf 48934106603545) (lf 3260771)) (node (node (lf 117110136348821) (lf 112158642536524) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 7382696016) (lf 12416524441) (lf 12416524441)) (lf 7047258181) (lf 94562496806956)) (node (node (lf 6241361941) (lf 1130538756467507222) (lf 6241361941) (lf 6241361941)) (lf 125907840344261) (lf 16577650871) (lf 774702703086764056))) (node (node (node (lf 11074183301) (lf 86869740879902) (lf 11074183301) (lf 11074183301)) (node (lf 12416524455) (lf 6789077436038792790028) (lf 12416524455) (lf 12416524455)) (lf 6510223433) (lf 3506491)) (node (node (lf 1171471) (lf 98962489475124) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1107967979624955926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056413) (lf 3277175)) (node (node (lf 100615582834823) (lf 1130512367248523272) (lf 100615582834823) (lf 100615582834823)) (lf 2056383) (lf 7986798631) (lf 100066497658934)) (node (node (lf 855771350710796430) (lf 1130512370469748792) (lf 855771350710796430) (lf 855771350710796430)) (lf 963880284776317062) (lf 114852565098911132447113276) (lf 83569326686232))) (node (node (node (lf 11208302727) (lf 7822320299542938452008) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 882782498684698636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 134704470319301) (lf 3457357)) (node (node (lf 663567) (lf 918834385984782390) (lf 663567) (lf 663567)) (node (lf 135802102669479) (lf 1107975676206350372) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 3473791)) (node (node (lf 3825410071) (lf 137998105378828) (lf 3825410071) (lf 3825410071)) (lf 12685058205) (lf 13429788191944845590604) (lf 13087244352)) (node (node (lf 319523) (lf 138001997561926) (lf 319523) (lf 319523)) (lf 57730333745221) (lf 3326217) (lf 756690505747988508)))) (node (node (node (node (lf 1138821) (lf 954848891231698972) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 138005219033198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535388872717) (lf 3162407)) (node (node (lf 900803497552822404) (lf 94564442964012) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433769) (lf 738668411596603406) (lf 1433769) (lf 1433769)) (lf 103367511432038939215052822) (lf 3440987)) (node (node (lf 99516071190675) (lf 117654187327552) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511025036863824265240) (lf 891820484265033796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 942181) (lf 107212987432990)) (node (node (lf 101165338640532) (lf 137998642298900) (lf 101165338640532) (lf 101165338640532)) (lf 614467) (lf 16443547861) (lf 8456503363))) (node (node (node (lf 2483134469) (lf 918821190502973470) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 747672311913824264) (lf 1384489) (lf 1384489)) (lf 7449747471) (lf 3391797)) (node (node (lf 5167751181) (lf 95663954591790) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864341) (lf 828743700665794580) (lf 64325255864341) (lf 64325255864341)) (lf 53332287332425) (lf 3228009)) (node (node (lf 47832447000599) (lf 116556689277012) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 134148204101712) (lf 516139) (lf 516139)) (lf 7852564549) (lf 95668451147822)) (node (node (lf 121508719730837) (lf 137999715794980) (lf 121508719730837) (lf 121508719730837)) (lf 117111747289221) (lf 2023609) (lf 6641611576436974796824))) (node (node (node (lf 1006706695) (lf 7822194198753371848744) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 738667310071709708) (lf 11342749833) (lf 11342749833)) (lf 14430150867) (lf 3522881)) (node (node (lf 3154370575) (lf 918833286473154612) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 7305739405685070168100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1728715) (lf 3187075)) (node (node (lf 118208171532435) (lf 137997836976136) (lf 118208171532435) (lf 118208171532435)) (lf 2056347) (lf 15503777959) (lf 112155286855744)) (node (node (lf 8191210140077751713934) (lf 138001058201656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1646665) (lf 115457101795695841518534718) (lf 7896107267041817853976))) (node (node (node (lf 13355835527) (lf 954855488301465640) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 76972793921548) (lf 11611185293) (lf 11611185293)) (lf 1098999269653364932) (lf 3408207)) (node (node (lf 663561) (lf 954863184882860086) (lf 663561) (lf 663561)) (node (lf 7010591510958326464662) (lf 9002839861568947552294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 83567380529176)) (node (node (lf 48932092846103) (lf 1130538755796418572) (lf 48932092846103) (lf 48932092846103)) (lf 4362592311) (lf 7449960495) (lf 963880284506996808)) (node (node (lf 1466531) (lf 16845045840) (lf 1466531) (lf 1466531)) (lf 48933703852041) (lf 3195157) (lf 783712103512260636)))) (node (node (node (node (lf 1138823) (lf 756691603112132638) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9076437670186895654920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100344237589254090412032012) (lf 3326247)) (node (node (lf 900812294652502148) (lf 963864884700430380) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3691421747) (lf 828740402667782158) (lf 3691421747) (lf 3691421747)) (lf 135804116066455) (lf 3318163)) (node (node (lf 86321931657349) (lf 8456503360) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 107759119564868) (lf 101717107974297) (lf 101717107974297)) (lf 1892581) (lf 86867861594142)) (node (node (lf 253979) (lf 1130504671606538262) (lf 253979) (lf 253979)) (lf 1728707) (lf 2023543) (lf 7526974227183351070744))) (node (node (node (lf 4630814725) (lf 86869740617758) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 882780300735184904) (lf 31338833174537) (lf 31338833174537)) (lf 12322920488879407054862) (lf 3408183)) (node (node (lf 95118293049477) (lf 918829987938271278) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 1107966880113098772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12691792317210304249880) (lf 3195245)) (node (node (lf 84023517546404981246148614) (lf 137997836312584) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 135247849947224) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892455) (lf 98960543318068)) (node (node (lf 990895282651873428) (lf 137999850012710) (lf 990895282651873428) (lf 990895282651873428)) (lf 8412670172895966150788) (lf 1024123) (lf 810731502253277208))) (node (node (node (lf 1543626759) (lf 7379517376979811090472) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 747674509863337996) (lf 11745468587) (lf 11745468587)) (lf 64327403610181) (lf 3227973)) (node (node (lf 86871016292486) (lf 98964368785460) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 882795692287361060) (lf 65424767508519) (lf 65424767508519)) (lf 1810525) (lf 3416479)) (node (node (lf 6715326495144419672198) (lf 675616911731638284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362575917) (lf 13282128667113555558440) (lf 117653516083264)) (node (node (lf 794655) (lf 1130512371275055172) (lf 794655) (lf 794655)) (lf 40136939708425) (lf 3293443) (lf 918817895189413912))) (node (node (node (lf 1122313) (lf 783720899605282860) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 76973196640268) (lf 61026049810471) (lf 61026049810471)) (lf 9003002017000365523092) (lf 3391829)) (node (node (lf 10134659219) (lf 100064014860342) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1107976775717748774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 107212585041944)) (node (node (lf 48929945329673) (lf 1130512367651176462) (lf 48929945329673) (lf 48929945329673)) (lf 4228309039) (lf 7986896979) (lf 112156629106755)) (node (node (lf 88255274378863047984037892) (lf 138005084799056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490503876) (lf 3326231) (lf 819740900531290140)))) (node (node (node (node (lf 1335435) (lf 774706003769131038) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 6789140484234552836104) (lf 100616656707719) (lf 100616656707719)) (lf 121509793800333) (lf 3457325)) (node (node (lf 9597722763) (lf 810743596881182766) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 78072708202510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108003719927611542) (lf 3490145)) (node (node (lf 117108257235077) (lf 954875279510765644) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 108858631192646) (lf 12416639129) (lf 12416639129)) (lf 8929278100447367282850) (lf 92369916002344)) (node (node (lf 1269907) (lf 137998776336406) (lf 1269907) (lf 1269907)) (lf 97926681115943860034904130) (lf 16577880279) (lf 756688304577249304))) (node (node (node (lf 13221568645) (lf 918821191845249054) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 1107960283043332104) (lf 57728185999397) (lf 57728185999397)) (lf 6510223433) (lf 3211577)) (node (node (lf 918820095354028164) (lf 95665968119854) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 747680006884605974) (lf 134702591025317) (lf 134702591025317)) (lf 104576584825608356753915930) (lf 3424627)) (node (node (lf 118207768879251) (lf 1130485978969063432) (lf 118207768879251) (lf 118207768879251)) (lf 1548443) (lf 7047274535) (lf 98962489499700)) (node (node (lf 2080563215) (lf 137999850258470) (lf 2080563215) (lf 2080563215)) (lf 5839052807) (lf 2056427) (lf 900803493190172696))) (node (node (node (lf 4764917767) (lf 92365419708456) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 828739304229896204) (lf 15772016811) (lf 15772016811)) (lf 102762974726248130400632900) (lf 3162439)) (node (node (lf 122893) (lf 100062001102902) (lf 122893) (lf 122893)) (node (lf 65424633159703) (lf 90167201890340) (lf 65424633159703) (lf 65424633159703)) (lf 6510321693) (lf 3359103)) (node (node (lf 13745439023113) (lf 1130504670935449612) (lf 13745439023113) (lf 13745439023113)) (lf 8389107765) (lf 7315742795) (lf 6442999872)) (node (node (lf 532505) (lf 138001863508036) (lf 532505) (lf 532505)) (lf 48933166964745) (lf 3547567) (lf 83571340214296))) (node (node (node (lf 79791760605869319544422404) (lf 810742499382820908) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594852366) (lf 1107962482066817036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 52232775720983) (lf 3424599)) (node (node (lf 1220629) (lf 963882476215304256) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 101160975990840) (lf 31339772813337) (lf 31339772813337)) (lf 6376054815) (lf 107212853215260)) (node (node (lf 5973155865) (lf 137998239645710) (lf 5973155865) (lf 5973155865)) (lf 8523341871) (lf 2007157) (lf 116561319559252)) (node (node (lf 125906229469349) (lf 138005084799064) (lf 125906229469349) (lf 125906229469349)) (lf 13490487432) (lf 3473693) (lf 963856087936139292))))))
set_option maxRecDepth 524288 in
private def p18942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6be1c980f7035e029401141af86ce0d0419f81af025211a426a441f813e02f2175c385070e08b2141c3930a6a083c0898127004602cc1db4167952e039c57f40f987060bba017c29107ea0214044808b04a2093c1248097005e0e4c0cd879b02ce0e1c3768b7905d6066c1c9809f050603040118351083e03e459e4167805e0f3c5ec83930f32107c0598b3d033608bc376802301ee044c0e381c9070a141c5258a5714d2059c5e98a5b14be0b545794a6995762a1c5628abf1586079429481f714c301842aa86ab0d9e183c066821694bf120c16a8af094b71ef40f187ba94af2bfc57e8ac114ab120c0b48bd29497039c52287ad153a10ac5514a4581ce2a5c54d850917b91eb60bf85090f6e1ef417d87c68f3302a41cc80c10f321eb41a182c7018a039c3eb8bdd15362a8c5478a451551031652481e303c21f043d887cb0806031427b80cd0ae610dc33286d70cdd29265ee8b0515c22ccc5938a45855a05fc3db47d783c6078422287c08f5b007c0cd839305d707345bc84c105d51ea613f85b916a100be1e7822f0f52074c0cd802e8f530f3c117819d005e025a360c17f02e62aba31fca4f14de296c52281e50a5207dc36080328373192435a402f872606cc0dc84ef09e21e641db8521005e03b431f87a914b210ac53047a981da1ea453a850902fe10f43ea47a98c1a294452b8a6b03ca14fc030838d0ab61aac367860f0cbe08641e082d105aa11ec5cd8a4a8c7f297c5398a7b0c1b05fc28487ab0fba15943ea402f8c1a2cb45378b2315ba2c04595802f0c7e1ea2306c1f70aae1aac367860f0cbe07d45278a6914b629540f2838d00c208641e082d105aa11ec5cd8a4883eb1ac435d864103ea2c9459787a9160507de29e853f15e107d635686b10da21aec306864103ea00bc56887a915c500be0f2802f04ca07da3d4c17f0f5202bc3ea87d716521f4a3d4c7ab0f521eb4594c1e30b0e0c4a0facb2915fe2bcc56d82ad03ce09940fa4bdf81ee04a25eecbdd03be1f7c2b987b297bb245c2b988ae97b7077c48789171212237c457859b019a129c5524bd9813e03625ebc09f01a92db604f80c085d706740e381cd0a0e2db41c98b3d01ee008c0ac80b301420c743cc835105d616ca5bcc19b098e133459e81cb039a03dc04f80228f2300745bc40fb833a03ec26a46f381b2096404f82728ddb1bcc0f181e10dd91bce3ae81df0de5074e3c881d297ab0b8437286398d9a18e23ccc3930a620edc277846d1679074e0e9879903a21e720e9c1d303b21f8a3cdcbd517ae078c0eb879a97af2f543ce81d50f8d2f560e981e103be20d25e9c7c503c61f6a5e8cbd117a6078c3ee87b70b0e1f625e9c7c1088a1f1a5e8c1e103be2424463858712292f3e0cd81b8812f025c5e6c1e303c207743c94bcb813e02fa5e4c1ed04b2008a5e3c2d704312f1614c835097871bac3554bc18cbe1b3c2f04bbf88be2ef636c86798d9a19e25ddc03f076915f628f85bd0afa13525dcc37107110e861c583a0976f1b3c32f4bb583ca07da2e0c5b70b8107e62de81f88af70e2c29383e5074107e62bd84d480670aac294803303f12ece29383e70aad2ec6187860f0d9e18f2062c40309b6105a061c0c3001e03125aac38516a92ebe27683a508452eb61b085650b892eae0ce81ca9753176c302479183c207740eb8790812f025c3cc81db0f8d025e0ec81df1001025604b800d01292e9e0328094974701cc5d14ba58dbe1a625bcc159013e071a004c00900022de25d1c395092e2e862a583cc88d707ac12382e50455119e233846b09a9175629c85588ba718f432085d30baa1b0c3588b9f8b3a143c2ab4b93801200045c94b9d8b2616ca024c04908da04a231fcb950c7d042e36786aa800f001c000810b061d2e6e07b81588bdf1aec320410b821617bc31f4b9988aa12ca360cb990aad17be36885ee8bb31764360497d92fe25f426a4b99972a1ab25cbc53500960eca5cac6d10c1906860d080a69727149c2ab8b7707452de62598b7907452e4635d8686971f0e541e34b8d872a0f225a7c395171919c65a78670971b153c1e44b8b8a9a08aa0abc0f702ad2e261b481b6970f049408a8022970b044408f8022836f13bc0db4b8389da11c25c0c39507992dfe1ca854f07991b160f5854f045919b6370866c8d73196435d85f08c671b1435c45df8bbe18ca5bec6d10ca92dee2a7822a8d031ae436286568cfb1b8433e45dd8bba19c230dc6d70c3519fe35086808bb7176c33f4b798caa1b4434240bb89e202ea5bbc6550da21ab25bac6310d9a1b625b9c6df0da52dc61a4828a96df02e40dc4b6d83da07bc1a84b6b881213525acc36f16b117ee36b85fa96d32d841c44b6781a6073207dc0fb039518be36b862e96cb112c2464b6384ae0d941a84b618daa19325afc36716bb046459e4b5b837206d41b3812896b30a5c1704b578242064a5aac19d0286072a5a9c53107691bae367860e81b7036c00b80dc8c9f1bac1c485df0c9d18ae2ef862a96a32d242e64b4f8d7a1b9a5a6c081028e06425a5c27f16931b9c5a3c6bd0c5118963708624968b03dc0114b43833a07325a0c44f08e51b5636b86d48c031b8430046098dd21a8430446df8dc21b7a59fc6df0dc2192a05dc19b01760da40dc41b78336046c0db4b3d833606da2b0c08b03250d362b0834d09a9) (ReplayFast.packedGroup 6 0x1541fe8adb03022c942418acb0f5a29dc45a45f785b205ac5cf86490bed2e7e29d8b9e97db0e2c1d14beb83ce086255ac1e70a7e2ad23d6c27515ba14f41c68a2300aa0f0432f86cf0bc201fc001802b0f5a2afe0fb81bd01922afa5f4c2e500e22f9e53b822496f32b7429e8b7894ef0a1c53b41f795ba298c0fb4be58a7e079c10c86170c922e7e35a86cb173d2f8656e83f303d607d45cd82d117c22aec324816d0bef179c2fb87ce97c7156456e4be18d961ad456e82d105ce2b9429d8b9e80932ecc2ab8ad70a4a2b8c1608048973707ac5cd47a183d607d41738ae5090a1e825eec02902ee01fa5edc1c300fd2f462f386490d6a2f1e2ea8ae09777120c1e04bb180a62ec40f58aca9763014c0288acb15762e6e17281f496f7028c26a4b798bce192435a8558950f14940b341b98a9a2a1a0b1c1b90bcd04de0798163026d2cae0c48b2a96b70f3c5c643cb872a01cc24b83ca96a701740b04b5189da11ca59ac39500d20f22599c46d07692a7611b80530a8e2a72597c175055e2cb235bc6d10d6d1626297845d0b112cb611b82d717622a32595c03b0125190e3708643066d0b361b282cc965306f406d4b2589060e3459247a589120b643d24b25846e2c92593c06d14b92c962a48a6d16130b5453a46b98d722bc2583c03b011d2c160f581f4953b2a342ba859d153a185a580c5a705e92bfe0c1809288f300ec046447588ea130c23c4ab380c22aca57ec0f308b204dc25985f70c921a2241dcabb13562a2c0e381bf10752bde0b98aaa95e705cc56d41ed88f612040f6815895e300c4079845903460422562c39307692b0e0bf8ada94db29b41e04ac189de06d255fcbd715152ade01a845901e60e8c09b86530d9e17ca55ac2d504311446288850f0a1a122436082d91537198c54d859c956729645368a8d83ce2a3253ec2d705aa29f45724ab18aba15a2557c275037a2f5a556c27501b129b6536866295530a1c52e4aa582f601fa551c47b07992a7632486ca8d471b44351851495371a5c3644a9783d608aa2ecc5d90cb51b0e36786c29527169c1e64a8f83ce014c546c547178d2a1e173822a950b0e2c01683a2950706145cd4a7d892e2aea12fc25f06a129ee0168a5494f306fc5454a7795c210cc5454a7583ce152410c4a7381ee2aaa3d0c31f0f4129661c6854509020f020fbc1f714b2288c0348ad907ba2b6a52cc0e307c22a2c0378ad883ef013452c8a2300d201940338ad9157607dc1c68adb090629a653483c094b301340718a8b00da01bc0358acb03ee2b6455d823b15b60e342418a5907811ebe3d7861694df0b040944a6d8d2e1852534c66314af295c2a84a638a462b7a530c5230aad297e0358a5d81c62a2a52cc2890aad295e34b86b285132edc35541ed85d22b920e1c029155603dc0168ad7072600ac01289af1356038c545809f004607bc0f68a5706a2070c1448bd694af09c40d5841e94ab0e2c2978457074512861ca83f51775127e24f84c90941292e03a8b4e9493113c24e4a4788b20e8a3d2c6c10f4a04da3ebc39316a51f3e0288137000601fa3dbc2df0c191ebe32486b50aa500ae0158027149d1eb61c683c1026a1e9616586608f2305b424187ce8d83151424483c08c7f059c02a86298d6601fc311c6970bc90bde2a5806907950bd617a834305ed187e01c8b6c83cb015c0df813480670794019460d83ce0cfa20ec1e705ae08e410c83c59786156219fc53f00ba0862167c395078905860f380f302c20b5410c81370c260b2e35d85f4856301bc1e44265859e0cec16541f580ea2dea0e5c1450a0e12720e2c11b09de11ca0d8c039011a005c06041af83d2010c1034171803a02cc5ad40fb8b6e139c0578bad0aca09ac053c6db010b1af430f402f810a022404583f5052200bc128824f0492029a062c6510c45029e19f833906760e4c04b879b0dda0d9c05381c703960bbc2608507083a031414780d8818b025c0da879b073200740688b5b074a11b406280ed1492078c0f087a7015e1f02062c0c50fae2f7407d8a5d14b2295452340fb8f5a29da053c09706ce1bb43cd833f067a0ce41c983cf045e03ec0b880f7004606bc05384cb039906be0e281ae82e3025c1c981b509de13c41db85210a6205c40768bd114f2298c3068a7c82e305c431f86c103ea06c40fb855683632b745808b2b156a0aac13287a482e329b45918b1b03ea059e29e855681f7025c1b386ed0f360d0419f833906760e4c0d581b102ce03ec0e641678f360f3c11784c909e6141c0e287910b2e18a4158816715b605c455942b18d822f4c15887af15562ad45568ab115060794294853d14c11ebe3d787b7055e0aac522c5ab15c50ac63608aaf15a20ac43d7c1e309461f0c2d5847285631edc15885ab160d18a607387af0a1218a40b9817f150118a607387dd0f561f7c3e385b706ea172c373828f0d7a2f743d986290f73095413f47af82ce2a34542817182e20aac3ccc7b703c61ed23c8c79b05e21e4406083a5051e292c52d879901ce29143d68a9305ae2a923ccca5b17a61e643dc859b02ce2b6c3d78ab2949707845ed47b997a6296c3cc84810b362b645588afd0f5f0aac3dc479995ee2b945508b09166a2adc15582790f5d107619f833b03561072234c535041d107626481c5013e03f401140fb813e008c060841d01f5)) (q (ReplayFast.packedGroup 6 0xa142a6822b04520b441438a7902710a160018adb15ba2b641ee81370372060c55d84830a7a0e341e086630d2e1acc0c48ad115ca14442a841b995ba2b6456d83dd000604dc01d853d071a0a141da8abb09060f04331865f0d2e1b3c359868309661154128808d003204a416081b8876b0a1456e8ad915b60f740018137007614f41c6806501ee07b41e0865f0d9e1a0c259845502520c8c0464285850a2b7456c8adb07ba14f41c68ad104720ed455d848314da2ad21dacad115b22b6c56e83dd050a08e400181370a7a019407b82e90d9e1aac2ac42e983ce0e34307865f04320f04168847b02b10a16565800300ce04dc01d81618492023209bcadb05d22b2c0b08aab15b2000c09b8abb030e0a1209bcadd07ba14f41c684830782197c33086cf0d761a0c2fa84b3026e116c16f8b7e850b2b7456c8adb07ba0584555800300ca0a1457285ad15c6116c12883b5007e02321dac3f708ea1f32142c28515b90c4e1c6803508ba0e8c176ca570cb50ba60b08aab15ba2b6400180670496058c5728adb050b0f742408a590cbe1b3c34184b308b6070e2d88ae283732b8c292855082c32b640b08acb15ba2b4411c8adb07ba2aac0dc8add15b60f7411c8ab30b562b920dccae3150e0abc22d86b10d761904343831303c612da0b0cad902c22b745688adb07ba2aac29e838d000607ac03381c3157603cc24181b907822b9432f86610a9a1b3c35d86830bea12cc09b845508b611641688ae315ae08ac2988393007e022c1da41c38006019c56c8add15b60f7429e81c3045e08b4572848114b2198c34b86b30d920a14168859d0a1e1542142c003045e019c0f58be715b1070e001806715ba2b6c1ee853d038608b45728a590cc61a5c359855882c32b6c5688aab15ba14f41428acb04720ba455d848302c10ba656d8add07ba2b441428acb04722acc57282e90d9e1aac5438a4485d3000c03281e715ba14f41c6860f0cbe086410b83c105a209d423d8159003a0ba406c8a8a85d310cc570428595ba0f74555853d071a000c0f58067050a2b942a682e91576120c1e086630cc21a5c35d86b30bea04dc168822b045e2f8a174caab050a2b940018067049208b2173c03517662ddc0c2428595ba0f74001848114b2197c36786830966115422d845915c62b5c2988393007e0ed4001803f00ce0234017800284a708e454682479786155a116c1eb05da2e2a0e1c249000506e61c687a482cb0924565400395ba288c001822f04862b440b2805517622b620b2ca2315ba000c117823b159605940f580750a9e2aa4114416595ba2b64511800304762b2c0f5824315a208bc0b28be91575059651181650372288c56e800315b214f41c683e1038611ec1e086610d7617d411d8acb045e297423d81eb050e08941688b290271070e56e8a2315b2000c11d8acb03d6090c568822f17d22b74511800304762b2c59381c283ef07ac173854d044d070e55d8add14462b641f0800304762b2c0f5824315a208bc0b18ae509122b6c1fe8791063e08941428287107505c6278817083732b74511800304762c9c565416383d606e2001ca2315ba000c1f98ada809b1b2c024c59d0a1e154a015c6d70ced000e511804d1596014c56e804d159614fc56d8a2300062aec5f186b30d2e17940be81c2800701345658add0a7e156456e8a2315b601240268acb0a7e05b40f3847b0d561acc36786970be6183c2f2821700fe09d4001802b157e04d2026c163009a012423d8adb1446091c5f041858716149c523404d8092288c0b18185009a014c028804f15962aec54581eb0a9e0a1c116815501d22f5c527418595a2058c56d8a2303022b740248185092e2b9429d8be30d661a5c2f281c2830b2b440b18add15b601245118abb0bee2b940c283c300ea2b2c1298a7d0b4e215a0c2cadd15a22f1c56e8a2315b62aec0c086ab0d661b3c34b860f0bca2ad403f8b251595058e5118add009211ec56c838d0a7a01541e086630d2e1acc45a404995b6288c56e83c503ee058c572853b05d2061407b876f00e611ac5418acb05a2079c02982190c2e192435a80488edf0ba456e816315ca14ec0fb83c515b6288c56c83fd00aa296424086630ede21a434b831d0d662a0c5d98557150e003456b852116662b8a174c16315ca07dc1e28adb14462aac1748ad908d62b2c0298a2315b62aac56e8bd117b911ae1238b9a85d3015452c8bc117b9058e0fb83c514460ba40b18aab14be2a0a0b1c3c503ee2b6c5118add0f422b642a580730b5a11ac5718acb0a4a14fc029855702c62f723d0c17700522b7431f852514ed07de56d8a2315ba2aec02887a1159607dc572848505be2f920fbc1f715ba2aec5cf854b0f422b2c29f8a2315b601440b68b7915ae0e4c1e64b9f878a2b6c5118ad907fa120c3c8832710d12dfe5728a778b5a2b8a3d0cadb144605b41e282470f422b641fe848310d11eb61c68bba878b2b6c5118add15a206043d683c500e629dc565853f00a62dfa20ec53f08392dfe5f186b30d2e17945ed4b79805a18a45d94007935e26ac22a8007055e119c57143c594462b4456e8abb00a229dc565853f078a2ad22fbc4850bed2c960158a2301c62a2c56fc28717b129de3d6807516fd22d65308ade8f5b2b6c5118ad103022b6402a87ad15762de40e1c07f14be070a3d6ca2315b2) (ReplayFast.packedGroup 6 0x1940038ad9026e01845658add03062aac56d853d07ba0b9c56b803f0011013609d8022801309240484007800e000c0248009026a2b0c568400980920024117800315b6001c0ae806502e60422004cadd000600241fa8ad715b60f3c565853f000e0574024806505ce2aac01d804d013a2b42026cadb02fe001a004cacb000e0e54001804900ca0f1c1e48493092a147428b8adb15c205fc5688009045e2cac57b400995ba14fc003815d072a000c0248065009a2a2c0048ad707ce2ecc17386ad15561b4401d80f70caa03cc0114009800e0e54001804900ca26ac4d7803f0766128427684d5081205cc5398022800f0024001804900ca2d3c00480030092019456e8acb0a7e2b6c0038ad1030e04e402b8ad707ce0b9c5838aaa80af000c024818700ca00fc04e404d800601240c38add0a7e079c032805904f2085c30b86490d6a2ecc56b803f04a2024a003c0490012000c0328adb15ba2b2c29f8239013601345658009072a000c0248065078e29f456e823915b6015c024800303062aac004839500ca0f1c09f83c90a2e147424a803f09420ecc0118409000d01365658009072a000c0248065078e29f456e823908f62e8c572853f151a185c32486b5009904e60018049030e01944d58add045e024c595803f00722aac56b8a4f08b20f9c0d187cd15821e5204dc08f007e00ec56b8aab01130f9c173405795ae0f9c02b40098006012456d8009159604d4568809b030603dc01d854f01122b741fa8ad70a4e0f3c1ca806517460f34572847b0a7604e42ab85d30d620c3c35d82a10d0e2e6409441398006026c02480650076060c09c413584962e6a04dc00315b60024565854f15ba0fd456b83cf072a01240328aab08b2058432a86d10d0a07b2004cadd0a7e022400183f515ae149c56d83cf0092015c5d18ae5013600ec07b813502ae11ec004845508ae04a457182a105822b4411c85d3061d055e02480f7000600ec0448add07ea2b5c29383cf00ca0564046822f0aae2e4c35884550d7604a432082a1062a0c3c5684135800600ec024805715ba149c032813901ad026e56e853f00060fd456b852715b60f3c04d8aaa81af14fc0f382470431022656e800307ea2b5c56d83cf072a012403289ab05a2035c56581eb0a9e2c14362822f011602245d183cd15ca125429d82e7155603dc0ab802305d603440e640d7879e000c56d83f515ae2b740248ba315ca015c16b8ad10a7e0b442938065026a2aac01d80f7150611ec0b185570d621aec34384b308aa115c06b416380060124032803b027308bc0464135879e000c56d83f515ae2b7429f852701370bb40b0405795ba14fc02480030306061c5558ad104720b9a024c00300922aec04d80571516017c56c854f0267019c0f58249050e08a204dc09b0006012403381370456153c5ad409b95b62aec0b48add1576026c024800300ce017c56c854f02c62b942428b8d079e0fd456b85270012115c0e1409b957605a455d80030092058c5728485049607ac09b81f505a2019c04d8311079e0fd456b8afd021311e4555409b8092000c12581eb026e07d416880670a9e058c5728abb090a2b740c48aab05ee2b5c1fa8b8c80932aec56d816900062aec565813901362aac01d804900ba04dc034809c81e7000c01d8add0a4e0e2c00e809f149e00c41d18a5508aa035e5378ae2813b0944046409b80ba04dc0018adb009201a40018251030a0232024cadd00ba04dc001804907ea2b5c1c583cf15b601a41ca853f03ce26b44d48189155603cc22c8161006a196c32986590d2e1b3c35d86150ba217cc2f8800b15e2042404c8a4f034e069404d8a8b013a035c16f8ba115c9035e02e81e704362abc099409d88f604d40de80d6813701740df81e5013a026c099847f08fa0b6c16e84bf066e06e4349404995b6000c02481891556061402e813700d209440484185800600fc01c818515ae1ae4527418580062b74012803f15ae0f9c0c240498006017409b806900920b7c572854b1719012602e813715b60ba4001806915ba14fc188822f0c1a185c32486b50d962e3456e854b00922b92188c13705d2000c0348add1656024c555803f15ae0bde1c5852707ce2ada0b7c39508f60f1a09ccabb1596017409b8add15a208ac11c82d5079e183430786130d9e1aec31e85f515b605bc18882e903aa04e2174c39505d2000a115cadb157604dc1ca800315ba2b440b7822b1596079c29f823905aa0cfc30b86490d121ad45d9855715ae14841fa84a108aa12cc174c47b090a0bdc572422b800604dc034854f171a2b740f581370a9e000c034824904522b8429c8287151607d41688adb15762b440b783f515ae149c1158ae5090a06fc09c85f50d761ac42a8422b83d604dc2a7800300d209240fa8395152507b655184b282c300d40c24137826e2b6c57b8add14c608ac55d80f70006019456e8ad915b60f740b0813702ba14f41c6810b04722b440f68a68821714f4174810b02cd08ae56d8169026d06e6350864682c32b2c0dc8003155600ec033813702ba05820dccaf3026d058e033824b02c504de09b8add15b214f41c6800315b60f740dc818903062b4455d84830782198c34b861504562b2c142c239156908ae001806703d62b7456c853d071a2b6c1ee81370372060c55d84830782198435d85f50492))) (q (q (ReplayFast.packedGroup 6 0x1a4a353c255019a1a9a35ec3850a0e05545d546bb89ea13e448946b9870a050c04946b58a0e051404e46a98a0e05145d546a786fe15cc3d446a5870a0544049432b817205a2136c4cf09961272134c26d065609a2350c1dd03ae1f8234fc1dd0df51a5e22584a708c51a5608c82648d1f0d5c34746938a660592348c11b036919961b3866485ef136c11482f68d1f0954135468d843a0bd2345c11b08e11a260a481908d0f15cc13f46858ae62d2c16041858a9a0612341c0a902fd03ee12a80fa8cef161c15b467388a603f2304c5050702166c304466980da04da32cc6590db1199e1c085050455199608c817e8cc709fc2f984368c1304c41608609038119865ba82b48cbf159427382e88cb7139c17b44198806106232cc67908c5195611080f88ca30dd4158463d8ca218f40f1883c8ca70c1c5dc46518c7a20b2324c35f0b0e092a246c5f10919191e0fd82c4843f087c177464586b22da4125463d83aa18f2320c38916c208b220ac5eb082918fe09084728c7b075c47d461786be185c12545318a62016a31ac45101f918c608c82c88a07113c24d448782420b22114c6dd044e142a067c0cf0a0616e42b984370cde19cc2ee81bb04521b9c0e084870581183e28084030c1d18ae2b9822a8c2f2dd415b460f845619c421b460d873203fc238460b824e2cf20dfc1bf0dd1123e1dd848e8bef166c15845f5820e06a22f9c62b0ce517c633f86e88bdb152c59a45eb844a1b722f3c53302ad179602380dc8baf0e040e082b1025a165c17945d380e62e3a02ec5d300ba018402f8a1880bb174c514805d1435174e028805300aa2af22e8c05307be152403f8bc105b9173e01e81388b9b01ac5a245cb8372189c13f403380662cc223fc45d08fd172601683b08b8f14fc2ab42cf88f60b3a2e2c6430c3209aa143c02907d20a1a2e1c043027114a629a85288b6317bc187457b808e14cc1618162821314d402581088ab300b403f452f849a0afc0b1452980962b12250c2790a5d0a0e14180bc82bf057c03f43f5883208640e343c985320bca019c03301de290a1e2c54f03450e9e260849c855b04fc07e428788b22fb2128c53502c5092629a8138826709bc09c408f807a0372019cb310066039c5534033967200cc53f80ed166100de16a84a0806700e404f8b310ab204cc1248251049e2be4573853f00662c641f28036806700cc1f68b36806714a429f8b0b00c6155435686ab0d622e5428a85ef00662c8455c83f50792023c59d815d03060ab418782d5158d04ce2ac809f0072018c04883cf074e2b9c294813316320e4c1fa8b37164214f42aa86ab176e14542888af9158e07ac14380d5026d04ce1d38ae700c600e404883cf0ab22cc41e2803715f214dc09943a780c600e404883cf0ab22cc404f826f018204e428b83a702662c641e28af88ab3027c01c8063045e15640468ae704de06bc06080bd0af304641b3855b89e22cf22acc063046a156201bc0370a5215543568b7d172a0e845da840b04c2187a2accadf15f10f1629f83c5011a0edc35686ab16fa1bac59b8161157206240c18b0b050a2b1a1e2c039078a29fa297c53f0476085a28ec05304762f7228ac54900c21bac556821681ab008c0a680d4878b0f141da451180be1eb2286c299058912fe206857a896f148c2a8428580ba0a1225ac6ad0aa112ce16880d68943149c06b44838a4a155a1dac031076911fe2978bec88fb0a6c07e4479853a03f2235c4f102e511a628484b4879b0c7c17a43cb8ab614342ac43c988da1f5a1e3c40903410f165bb83b687830edc29380350d5a2df45f643b78a4e15521dac40f0af5059e29381668767148c2a943b187c218fa141c1e90505094e29f82528747014c59640fb86c203ea1a6c5bf06990e7e16b8a9c867f014c5974337871a1b02188c06116110bde2db8bac85d713c45b742e98b6e171a0d4c19503510b9e1c5839e85bf0bec5ac41c1832e070216ec38d0781085e0f38216842b079c10a42db870e2d9a160c5b90b9d0ac62dc85ca853f16e42e4424b8b6e170a116c5b70b8908ae2dc85cc82c30f9c0b040f58ca203d2114c6510c1506fe35081be844f1a8434f42258d4219a210dc6490bcd002e34b800a84331af4333420f8d7a17aa0fac6cd03e90836366863083771b5c0dd41b98dae06e2105c6d70cc9070e37081c284131b8431a42078d761b1a0fac6bf0af107b6354851483cb1a9c28a41cf8d4a14520e6c695097d072634784be838f1a4425f41c38d1612fa0dfc693097d06ee34684be8373191419b40f58bda03d2005c5d7001506d60cd8ac08367018453a41a7872a0ac20d2c1e908d100ce11f803281fb067c07e41a383d608a20c2c1eb044d05fe0cd81b282e7066c0da4169833606ea0b2c1e9041d058e0f4820c82af07a4104413983d2082a09bc1eb044904d61c983b082130e4c1db40f383de0a7a06ec1e9040d02760ce81c8813706740e74093833a071a02dc3930765015e038822c8093152c1e5400980ea1b12003c393172d000e02d80070006012403280570012023401f83f680b7015c0048003174e012202bc003000e2b6409b806102c900260038ad9026e0184565805b1516000c0248065001208bc02b4009800e2b6409b806115960124001805b15160194004808b00af0a1c0f580dd02860892004c0030092) (ReplayFast.packedGroup 6 0x8e61188243047208fa11bca1f04762b22118c237144a08c411e823e944b2bb41198a30846f2b54566823714492c1e0a2849a94fb01ac0368a7c95fb137426d8902902f078c0eb8816957b03ec40d491f89ba136c26c891e8f4b005c3d246f183c21bc2413c4ff026207022c5c58b15790dce1ba837310910bd65b9822c844307544134147828e088417a4afb90be2b060ea88188c6313bc3184859834a108238cc71903aa1d8242acac110b2215417d885e95f313bc2384af7816e045c0bf47018e02076c3ae47058e0a076c3b04aab801e2aaa539cabf14e52a6601e808c95132a445448235153117d63f981db118d0d7640981db12290c6e28080cd06350bae1ae82ea89cb07cc42f42eb89ca17d20c2c1850711087635c82eb04392b76278811715b907460e881db03aa1f8a0e8c80103a220d2327c64f0bed0bae0f782ea95e70d6417d864916c22ee2175c33b053a0bac42b427d969209f2243c593090d2bc60a48ae780c6064256bc57315ad2b9601c818a95c702ec4674ae1846a28f22c6c37b0b1929b61bf8a6c9493141c5244ab98bce06bc0d285e515712b7e19d8bce95bb02e40b940f9853a03e256dc143031d2b661ac822c8afb152c2be439b88960e6c22f469782061a5a21bc25515250c7612a835b03710c6e2b9843685d30d7c17440f9863a03e210ec21d06361b2a331c01d0032036225dc2ff05c109fe13f86630c4e12ec0dc42b5852e0ad256bc37b0b1a166c0978bd495a3161c27181030c2d163627e858c886f100c21e8436817f00e405f4acb853a0bca16fc59b05bd2b1e1b7837511e90a9e15382668d0f189c343432f85f623d2151c3330546099a140c37b0b362f542fb41a38d72050c0d186ca84fb0a04197827c958b2ab42678bae8cef041c33b425180960942561c06301b12b0656088c1060e237a560c2fd0602231a55fc0110032023255ec58f0a3d2aee00b800d01812ae62768427099e11da55bc28f10bd170e1b3830d8232170c3324305861a237c3e3830510bd2ad6038828a8b83097405983c6895b12b4487426384c61702559c39908352abe2278aad874a2e0a2c8c9a9120116362cd82c084470a642c8858d0445097e2df825e82a305440a680229557003406c432b89e20d9c1954aa98be2122a52bc3670246295a13dc27b025a08441774aa7967e17da2e1caa30b860b12551c2c50a660b2254ec255124a2a4e1bf80cd0ae6140421e84030cc5087e1c2821e8f230a643c846858a021a12545c0af0aca09a2543c255014d295608e8a54944f09541334a1d84aa1a1e1bf80cd0d0d029e1b0860b014e09aa0d1c1a305e508fe5138a1d047e28ba541c4d1098e11c2307c573087a183a357c6330d5d19560a3865494ff132c05881a094fb0a641774a7b975601ac5a14a798da61b7c2fb4a7781fa15362648baa8347153403681a294eb0dfc2b9850114d22d241604a7380ca056210fc151043d29be2538b6494db1894534c57314d105a62778168830b192c36f862a80130614004813700e2127a534c0cd05010c36534830d06062162534c7bd06021e8a531c50105611a061a1868094bf05140c74a5d8b262966090826494af07f41624a5583fa0992315c5010c55293e031806b0319291e0a483c3093d291636d860a9487048414d8a1a94530c043a3419f86ca0e1c3328b5d016202dc26084c705b6067c01142c788262bea12dc5bf04b60d42102c365040a1644163404d82820132511c2131521286e09d8634943311041dd8434935f064c0c78065012126b622781c4833f067c14d8b6285c709ec19982e2935716442d9485781a6215a101c203023a09924d4c65b0bd717ac20c432b82460caa4bec6810cc91eb65eb800d16d91a065a1809f0f5915a63408568916b044c09180228833139c2b2841890d3112c0e643c188ba0f0242bc0d1004514be297847e907b011c09c483b8e960c04391482d866e24223b7c4ed074a1dbc237479582421e523f0c37306de20aa3e6c3710f991f5e5e78b3d00822db23e6c36f11451eb65d58b4300d603623d2c01d02b1019e03381368f430e942104795874a11d20b4c12702d11b3e27786ce883302bc21e841884d715941354791870a0d42347c0850d1d04ce0218132866f0d9c19b476f899e108237dc12108e9088e28f85a104460bc2370c5810d4516862d085a50a3d09ae057826a8dbb089431046d786ce2cf2141c04b05050f1629f83c4814b066c05246c180a61b020b8c00f02e11b4629c84b68d8b14943624631889e1a2a2ddc5010d4d14761b3863089430fcc28e419980a6128207ac19901e907d62dd81f48d9b141436645f786f617da0abc53302ad192627186488cbf0fa453d447f806a11fa305c3610cbd0cde277860a80bf017c19b42eb83360baa16dc19d05b509260258248834b012c0d246cf967a2f3c04f8b868d9b0e0415840f9843a03e22fbc4fd0bed073620184e1039918fe26084c90b2618fa365c143070a0bba123c247042d176616a80d68b1310b44be452f8bb216220b1c52f02c60af423943c58a4608ec2aa407580ea0f12364c3d502cd1afe02386be8d8f0b0c09546c58a76155a360c237030201fa350c41307d60e8226ac1e30d41055e15f815682ab141c2d381550939029627780a5013e13541a08bce87530ea41ff4153829e054c01146bf8586)) (q (ReplayFast.packedGroup 6 0x14a402d8121024e109400b810a82bf26fc21589b6805305941f08055045e057c014816d931210ac4c7416b8772093c1fe852882cb06040ba898a82bf18a41e541598066093c4a8842b129100ce29a8393049e01442df84d3069e133426381e9006625044a3857d12aa0b5c4a585b315f614dc127822f0522069435f894f054224f41d981790b621ac2019c15913d605640288535072616fc269834f099a131c0f4857d137a00cc4fd805307e610720acc22f00a200940af8afb099a14d40f48393098e16fc269834f0afa01cc291853702ca056407789b682cb148c57d85371386283c500805307e6298412386b304f2188c4c084a101d2264c0b2896e82bf08bc01289b513da057c35586b30dd6188c0cc897700d6279c25080e9130e258c0b2c26f013e0a0a0afcafb0a6e0eca0acc7af151d035e1f986c080a30094127822f128626c402889c502b2271c4e889cd00e6012c1c981e902be1aac35986eb0c4606644b989cb0942261407b8023013e035a0afc9cd02be0f2a0acc9cd00a2271457d8537049e250c4d88053004a08bc1f089c907961aac3758217085a09d44b9806b17b203ac4af40d781d2257a028c9b1049e250c012822f00a2271c2a483d7139a27442198973076e01ac1eb854900a61aac35986eb176e145431181b305ba007416582d108f605740ac4051939a26c40f48025049e250c029805113aa151c11783eb076e014c3598623059605f44e54051872a08bc2df84d30b7a0d3c26684c70092125c2a5857d079e16a429082d101ae2732012c24f045e00944a189b1139a265c029853f00a227540b2816b138a0edc3598623059605b44e5416b849e250c4e681650a7e16fc269834f099a131c0f483930a6a15f44e3816b0d562edc28889ca82d7093c4a189cd02ca14fc1178a61139d05961f583e1138a271c2a58afa80a3093c01289431362014c4cb89cd045e1edc30a86eb0c461aac148805102bf0fcc4e540518d8a274c35f89850052057a013c0270a461a8201bc41307410096127822f004a00dc02889bb1342014c2a38a8f02d61854311828513ba00b403f83cf15aa0e8c150816f05221a4c0b28a070a2e0b3c1cf416f801a011c4c6816f16a50a164dd816b0522069415083a280a3009401b822f052201441e583f107d626dc4ec81a505420e8c0b585d480a31aac35886b30dd617bc3118a8f132a014416c816b061e0b2c15081a5136500de127894d128224fc11787b70dd61aac309820705ae14fc12785530a1e1674242894a804b093c1178025006e25344a0893f12aa14fc142854b0dd62bec35589451766252a01bc3950b7e134c1a784cd098e07a401b89bb132a270c028816b0a9615f457d85331366270416589b90512178a01bc053006e14dc2a58a09134e0a140b586150dd6188c355899d07e62802165c3eb0ab100de02983950b7e16f40f48afb0a3e14842998037059614fc02985d90aae26644d2899f05121ab2165c03713422774503816b005a01fc2f189f905132df432f4037806e277402ec3e913f100de1f983eb13b500961a5834705de093c117802515f62c2402e8289059625344a0803712890b2e14482cb09050a262de89a1134e266c4cc8af50b5211ec16e82890d910b2e16a816b05960c4414289e8859716f430986150596188c3e7807f08f600b42d489e2890726ec4ca89b5136605ac29385c8804b093c02e822f0a6e00944dd8941132a26d41f0848313461782241c16b07c203a403f8959005209bc4c186bf1382120c35589a3976e14444dc499d81d201fc241896f0052284413786bf13250096127805d004a0b544cd89a3085626722eac181133d0096117853717d61bac3558025049e08bc4f489ed0baa251c58cc3f313cd0096117853717d61bac35586150c46184c2f78517049e2c641488025164225341ee8b0a9643093c117816b07c20c3c56a82a103490096127822f079625340b5830f00fe0a840128164963324fc4d089a307c21752585c9f907c2252a584cb091296279c1eb89da96132c244a283df13ad2c261e983e9128d074626a81d096072c0c1ea83dd13b52c0e4f383e713ad2bfe2a584970b512bee2df85bd03d20e4c29a851e8a5714ac22b840d05cd2bd629e853f13692b564f489dd07ae2532123c53f048d2b365d5863c945300b42968bec902f205c57d472180ca00ec57f471d8e4228a43ae471b8e3a1c7c17d871a959309bc1244aa196e6194252ec4ed08dd29560f980028cb319242c3865894830e040e0468b89de1a2a0b8c19b02e1209e1bc8826947f0c8452a4a1b8222286a315c37f0c55042e030810a8baf14142eb40cf8702033a06ac06b01a928d61bd88a0914f0dd41b8836f114d28c651a83e5148128961b0824a905320a42fb8838943f0c9452e4779895212bc3bc42ad821e0ab250bc0ef01ce285a071ca3f01c62a8200bc017001a02f22a7c54f0a3d242e48584a312211266022805a8483015c24c4233848208cc57a4907803a004406046f183c61bc20b4c36702d11e460ce8790901f22d459e480989b6136447e42ad88a60ab2258c4b10f8612ac48344b18962128c3e247e589be136c26c8808855b0a6c15642c783c607743fc423f83c607743f2423d89ba137c26c880e84730b1c581423780d200f4048423583ba1fd2118c231047208dc11a8241047d) (ReplayFast.packedGroup 6 0x16203fc035005a27c44f9853d002e149c176803080d7098401a802d13e2149c00b89f313ea1574137806a80f709bc4b240738a4e005c0008533026627cc4b284130062195c319807304c22ac44fa40738a66000409c8157007a2724121894880d7259420980378ad200c2016c42b141610ac01a80170a5a103401b8951005a0e845be86ad140a14f425b40378856134c26684c709a216241dc8001006d0186137805901ba2d7c0614035806a276201bc03d00c60fdc04840338066277c01989d9004e005c000806110d621942b28411109a09bc4b0403588562782019c037006600d407f8027002e000426384d100d614cc23b80730a7a01ec1e089f680f712fc5bb816680e727c4503840d08ba21b2035c037006600d401383b9002e0004099806b13e210341fb886480d714b429e85550d5a2df425f803112c900de01980ff0772005c0008a8300d627e422c803680d714f404489fa806f0fdc43340338002131c268816d0af611bc00080270772005c019803700d625941fc8865082627ca035c9f3004e0ee400b800104de0fe443588650aca213201bc03302da011c0138001006e259413780dd0362014e08c80c2806f00cc4f9841300d500c60188036806705b4035840d0002005c029806110ce0e7403989cf140600cc4a740738002005c26683470e422b3202cc26f0361014e000857b0772005c15e8a0d00b2014c1fc406b8002009c00b886500c30ee41fb405d8002014a02dc66d0635016643588670b0e214a029c03d057a062455f812880a31ab4368404f8862070a019c243005a00ca013c4d3098e108200bc04f004e005c4a689e907be2c2a027c017004e013c4a383dd1295013e1f08b18804f005c1e7804f004e001e0248006804f2c0c013404f802e013c29a8b0313d1013e00b804f00c625dc4f2803d000204e413780e112c5013e01e83cf00020242013c9dd07a227c200bc3cf0002009c11b80168093000426984c715921092013c04f00922774266839503d2131c2df84d3069e14d42be8a09004e26ec00083cf0a52001c12889f900a601445034053854200042bd82bf131a27340bb83a280a30a84268857f16a20af44e6807b0745013e02483cf07e20fcc02780510476014c52589b280a707a429a8027136d01464ed89fd15f614dc2a980070816000412482610d5a1adc55889f2809f01241e789d900020944294859300b5005e00b894c809301241f583cf07ce252c00082368093000402e894d079e08da014c02d097d009e2df85bd072a153a012c6b70dc2159a000c245049a000200bc94907da252a000c02500a2000400b89bb004e2824027804b05220124014898c809f009c4ee8291005a08bc5048a8f0c2a188c0298049131a05d402e807e80931afc2d9402982ea0cfc1d18a0705421a4a013c02913ba2814266802703d2131c2df84d3069e0e4c2be89e9085627c2014c24f073200b4024802913f21b042f18b7d140614b402782870d7e2632014c24f073200a4024c3cf00922b52014ca07005a08bc014865f13f100a60298028809f00b4029822f04de259c20983a10053197410d8aa4804f014c127822f0b7a145c29982010a6a07fc5018a0713ba00b401489e915aa15240138beb05a216a423d89f903021742014c9dd140e014c11785bd0092125c1e785a905a2009c5f585431409009e01686110c2a2df4311847f145201fc4c6845502ba2f7a00bc001049e2532000c051004a093c11783470696005c0138941128a14fc2938029128e013c000805912762e8c178895505ae154c12789550a4e14fc11785bd0d5a1aac5be86eb0d86085413a806108f616744a5857507ce02244a98bed127a14cc07b406180e6149c1278341098e174c5ec8bcf01b20f3c2d9800f003a1e945f6819308aa1b1a02ac04304de2db2027c24f0052251c29f822f0b7a013c35586eb151a2fac4aa82d115fd013e293853f045e154a014c24f045e1b2429383d500c2094c1c5853f03ce24dc09685b50d5a1aac3598b7d0dd62edc10b8beb05ba09d416984fb12a210cc218856f12761a8c0358bd90a2a113449c80990062002c5f683a109c207340e480f508fe07d2013c01700a200941178027005200b4293803382f60ec2014c3e113660f2c02a853d0d561bac10b827513c210cc4ba806b17b203a44b04027802e0144012822f03d2009c4d98053005210741f989da8053275c2de89e30052125c2a580490a4216a41e784b2804f0144012822f0a4e0fac013804f00662df435685570b8e2bd45d189c2806708bc028802707d6149c06b86230d66171c01940d7845e0144013803300a605ec165404f87d6149c29d85570d5a1aac5be86eb151e00ce4e0865f1371009e1f58527005a08bc2de8533006614ec2ab86ad0d561acc5be86eb0c462a141d08a8f08aa102c2ca81fd03f60b0c4c189bd02ea009c03f8959009e2db44b840338a660fac29385bf09a616f41a784cd098e07a406b83950a3e15f429b85570d5a1acc5be8623150a00cc07bc4550586165206bc3eb0a4e00b44da85c70d66188c06b89e68067270c4c9805302ea0b2a014c5bf09a60d3c26684c713c6275c1ca857c802f01440198159002e00a4236816a802f005c02dc5230a4a283200bc05100660564014815f07c2009414881a501ee0ee429a804b049e08bc26984c707fa)))) (q (q (q (ReplayFast.packedGroup 6 0x42e283810a82fb1414520417b86ee0b8a067c383019d03a61b380e882f30d8c33b417786520a8a0bac4fb143105be1b0826a82db0dfc534416b86fe1a12003ca1f0492001a0b4c70103c61a7a0acc1590e6a0c04399416782ce1c2c0f1871482cf075c0ea875c82cb07ac0f7831f0d95058e0f781e9059905860f1873c82bf0a5c56841538b36054a0acc2fd060e1d0a0abc14b1601004e009801f017a156c0604153852e12ea0a8c299062e0b2209cc5b709c606ea099c4fb08820eec21c405380a61922016c197005904a606e8a54824f2d0c53d80888217114c0a7849c82130c940c7404b8096192a043c0870106008a07bc5a70296127a002c09f0082001207acb4306722f3a075c1f908ce1652071ca1701c5017e02f84891535001600285cc81d3001440740e5800a0872070c0051169035e002858a81ab00140a8404d800a0132067c005044502660028856811b00140cf4089800a1b3a03fc0050b4101ee002815280e700145c2406b800a2e1a030c00501a901760028bc880b3001428f4023800a008a02ac4e30cb1014e02586d280a30d2419e82c4809307cc13440318962242448784a70f8d005e08c8646800b00140f1805300a20e4c1cb876d006200145af868b09f2005c22187390eaa012426c87590946142c34d86d50c921d9a027c4fd0b72112c26c850b0d321b7c33e82b1053e122c198804e80a71bfc0ee800480a31bc4002404b8dbe18aa021c3630351005e0f180168043086434e401783ae1c3a002c0050ec100561c28143079100160028704800f164c37d400580421e2c0038741066e1dfc2718719002a2d7c2608b550e960dbc00b8771000a20ec32240158f1615fc003874100421c643828337023200543bf402183be1bda003c70503be1bdc003811b0085001e0ef86f70e321e2c010877f09c601243c2844b0cb20144003830700961dc2028c77f0f16161c27180210c2e0cb401e404b800a1c8a024c395072e141c583402180421bdc0ef876080870e4c1cb8af880431c641c9839700421a2c38240218f16005c3b8800501fe1dfc2718043031e050c3a580210afe1d8441d836f0c89008607f8761002b010c0c781430e96005c3b88005002a008441d836f0e0a00f43a085790cca1a5413780c080871d8418f874b06de0c943a082f9007b0d7c5b48648806f13dc21d82f6806b165c27c865080672e94285403180621bfc278875109de1d543b084d709820e541cb844503ae1bc43878b5509ee2c1c3a287590946142c34c86df0bee1db2018c1dd0ec100b6201843d019d00961938090802f00b40128016805b005c1f183e707a60e5458e4025872a0e4c0128b1107da2c32012c3dd07b22c5200bc393002e0092014c3870d51009e2608b3c804b0e541c98b0f163e0f9458d4017802e2c4c1ea8b22802f0f6c1e88b16800f1de43c284a50efd00161ca839301160fea000c025000200141288ac9009204240b4800715f60d0426683470696005c1fe8487173a16942d18a9914e6018c04d81d2804b001402481090002094429a83930b7e134c1a784cd098e07a400b857d1739005e00285350096000426384d102c500160028077004a005c1ff8a4a802f005c0028031004e0394075897900aa259a00bc02d000a00c40138017005226cc11d83c50d561bac019841112c201544ba819913c100ce0028077004e005c00083ff10c900a6018802d000a005c0148b7d0d5a0f1425b8539137d00b6018802d13be103c4b48005004e039402a897a805b001403b83ff004a0014013801700022194501823b149626f2012c02d13d600b44eb89e90062001400b802916fa1ab436889ec800b00c40168005128e00940768962804b00f40138001098e0182002c005004a253c50589df002e14e401885270aa21ab45be83b500d200f41ca8027000207a41a084c712d200cc217897a804b280c002c0050062009c07380ed12fe01544b540058062005c002894d128a14e401a8939004a0ed201ac031004e0154217893a8067027c5e5808d0046043459e4005806a01a401e8031002e00040218517000a276c36886b1172202340ae8b8108f611a2002c017008614cc01a8539006e005c018800500661344263846f081a148c01e802700020d2c35b8b7d15620ed40b0826112da264406e805900ba14740614033806614aa002c031081a14e4291801713fe0014173802596fa00da002c40d071614e4291855d002e1b443568b7d004a001425f4043806a00f4000813904de00f4000813904c2148c01880170086258420886d10d5e2ac2021c03d000204e413085390a4600c400b840d15621adc01bc6ad096d00d601e80310aba005c00089dd0a5a103401a81390266098401b8966806b14cc503803113ba103401384c709a227e423784570a122472019cb7d00a100c64f9803313b227c4293801713ea1b443568b7d006201ea019c9f1002e00cc4b289f313b2149c0188b7d0d5a1b444fa403393e2276400b8001008606bc09c82a10a6627dc01a82bd0066262201ac9f10002010c09c853313e6009c02989f713b2131c26889ef08de115c436884f0aca21ba019c52708fe14bc5be8513096900b600b8001004e00cc01a802d13e214f4293807313ee01ac03f8965035e014c15e83131311014e0008043027206bc1a0834b13922a8c121894900a6) (ReplayFast.packedGroup 6 0x2c0f641ff809a07f20f2c4bd0b95073e2ce820703c900863198021039d07b601081ec83cb00840f2400b8042002a0e9c4e30b0e0ba20e6c25502dd07262dd891283670e941ff41ad835a1f6c0ef890e835b07840f187c4835702642e0416183c624420acc31b0ce218aa044c0d3011103d60e4824a81d70a640d140dd8ae60562023c0dd0bce011a052c1151559008601081dd014901662d1859f00b1035612e80d4814b1d7c0ed80218042086c01080eb0efa1c0c07a8789014a11ac0bf877706d21cac05781b2814b03fc010875f01d61df4381878909c6029439f8119043103d6010875f00420864010870301ea06b45af873f01fe03ac3be878909c6029207ac02101d61df4381878909c603d43bb84f1017202cc59e86d706760ce439f80a502061bd40268a77035503d601087030f1202a4075877d01ea130c26081b30e5602dc058875f03be1bd40268161013a0d0c07e81ee8367138c0e940f580421c0c3c484e307160e3c59e86d706d21cfc39585870aca073430540eb80421c0c277821d01ea1c5c3af878903be05cc59e86f501520cec19c836914361cac0d58777045e03aa0d5cadd0166079c02681fe81eb008410b40058356049407a8005011201bc0d9421d804208743af409b8a0e01ec04d421d80421c0c08d821983be1bd210ac5930f2907e65d48490804300840f186fc83d702645a141e7816602e40114021804208720e3c1b706721aa2010c021042903ae2b28244814b0e2c1c885870c922ef423240218042029412380eb03ce128c28481e30ea61d3c5c481c70e4d079e25581e681d7091c25184ab03c6075c0f580eb0e1907ae235875302361bba075c247095612a40f186ef016602e402680eb036e046c3a683390a9a2ab2075c75709461d4a052c0a509f213742db8391071e03ac0db89ad06720d4c2bf86a903d6092a075c0a509f2008411180eb028a1aa435a833906da0e1c11b821900de036404f8bcf098607e40e5421989f2127c0fcc59705621b8c36a864903c61cda0f7c09f031a293c01c802281d712bc07582ad03ae1c4433280a90af2046426e821f064a02c4043819281d713e426e85b707220e3c075864903d71b4c0e18197045103ae0eb8708814b07840f340a38a0e0cdc22784ef033602945a08b3d08e205cc2c7833906820eac0758bab014601ea052c507089e045409280f5014a01ec01183c3036503d6283844f09de066c04e8b4301ea01ec1a38b7a82b309540ac41c78aca07aa010c1c703f208640f78243048e078401081e783c61bba010c4f903ae08a43548339036e078c26e838b071e1d4c0f387370cca15e4054824d00421d3a126c4450e9d091e0f1875684871d940f181ef83f2071c3c181ef0dea1d7c0ea87170f121d7c35483870e620ce40db877d0d7a1d2457982370e7d08ee0a585a70d1908de0a28119021108663c7821583c61daa0fdc453029e044c23e41f983f21bf20e3c1c70dfa071c0fcc1e30e05071e0fc8215046e08ec0e384f5045e0e2c1c781e30e9e111428582f70d361c9c10583690d06105a0e3c23b046e08bc2db838b07220e3c3bb875f03f61cac2b280af083619ac10c80c502de0cd427d81c683f70da459e84c10f1e090c3a48b5503f509161c5838f039a2b62121c4fd07220e342cd8aa90bed090621e8416847708dc08c811b04761df40f3873e8477046c08c823b01fe08bc11184f507160e44230802b0d361114285423b8ee6079c39d4237843a1e22117c4dd09ce1dda0e9c38b071e074a10fc38b071e1c1c0e98712842b07e410a81d7043e0854100822983c61c32100c11b036e2b74100421f842a087c111c1e30ea5087e10a821d0af2078c0f38736843b078c3b242158f12085410dc717042f07543af42158af22b7439f81e70efa046c0db82018d220cec0598a1b009a008c19c81ff949e024a0fec3870132024a0f3c4e303cd07ee0ea871683f307e437781e30de900862858021082d07e60f081ee83eb01ac0da41ef83be1d7a0f5c38b071e139c20a865a83d301cc01183af08e1079e1c583910c92161c5df41a78396126c2d181a6837f06fc2fb41d38cb615940e6c6db0432106a0e4c57f0edd06ce28385028363026404d41a585320c5452b821f004505a608d816482cf0da45e740f986862dc2009c01301f100160098004810f004c04341278026049a074c01301d1038600980e081af004c06b40d580260352026c0130099033e00980ce8133004c04c408d80260232044c013011101fe009807e80f7004c03d4073802601ca035c01300d50186009806080b3004c02c40238026008a0b2c181099e2ab20b1c17f02e60ce40b0c4c1175505661bf87a8803f0eec510401b89ba08a43244013834a006c0098291051a1cbc3ae837102d21bb40b380bb17121dd43bd84e702ca1d1c38e8af30c8a05842bf811902c5004e00d87290f1a004c2dd872e8027006c0d2875d06b21e34147875d06ea05a43768167002605941c381590e8e1aa41c48aa70f01006e0f481e30ed205a437684430006006c147828d0e3e1c9400981f30e69006e00d801f0e5a03642b980cd153d06963b181e30f0d004e1b3811900261992023c249008e11d20cfcb05048103e606980d10046035407c4027804e2eaa0ccc0ff0351033e18c80ce830313b43d0415982b21c6a0abc31f02ad)) (q (ReplayFast.packedGroup 6 0x135400a834503d7164c0038a3f03d50d1615084d5002a0e1c3548013068a128c1a3c1dd03c61ff21a2c2a109aa00541c386a9065a0a640098235888600ce27a803303c608d219fc1e310710a660ee81e310090a1e2218286819f04641b3819b05320e0c06781508663222c251888c865f19942bc89071576056a17bc0d101a60bda196c29902860c5c32a86b901a2043c0c7425f91de17dc49741eb870e290c31f81ea81d313c40b880e8819f097c06741fb84ba0f1a04dc38703f60cac04c85c1013505fe00a879a81c303840bf43198a32145c2d4431380260c4c188801503c60ca40eb8319106d0ca60f1831d83ae20ba18cc07715790c4e00a8312862b02a412d43138f3615e426a4311802a0c3e0eb81e310410bde0878192806700cc2fb4015802a078c187889d064a0bdc178831085ef21d418888b309f20c4c454844506ce06dc11b88b11156004c25182f6862715e4188c1dd0fd90c3e00a81e304f307843d8427383c609ca00ac279002a078c4658273017605644614279802a078c46585bb10f109ce0ee87f0842b0eec58d406d80da1a9200ac30f03c6077400a413384f2142a00ac273100a0c4403b80150ffe1fd42fb86e70bba04cc18d87fa826700543fa85f70dce17742cd85730886033402781330ffa08543fc43118b761fa2139c3250af20bc4188827312310c4611b86bb0af20c9417882370026046436b84c116aa09e408c86d709820d9c0db8579101208dc009832505e225f422183430a160c3425184a904fa23e213cc6990d361b7c36a85f704f22372187c1dd03c607843c987cb041e02ec2dd87a684b70d5c513425984b20f1a102c039083d01fe5558b6c802b0d94192819d070a0a6400a820504b601fa178c1190cca1b5c05b80b10982013404e8ac303150bbe193829285db187c0c942e98f7a1f7c2cd87da84c70a5c1ad864d04c618bc15a41e989da07a2131c5b70c96193432186d504c50b9e09e8aca85cb10041cc842685c718ac42442bf810a2912122c24505c503f619d80fc848b0b9412282be85cb0f8c1f683ef146d0b8e5188a3a85b30b6440f42bd857a17c42c642dd895a23ea15ec4fd0579068e18f81a2853b0a74088863485b307cc40c4225844a2aca16bc31702390b561ba864e85a705140c842cf90320c04415411d8532170a087c10f023a008a166c32f11b105be20184e70b6e1594057841907ea19ac19a80c502dd0b262b282c90cb50b2e53c865a85931a3c36d42c5863617cc0b642c38faa1f743ef89a90f560a340ac87b2857f2c5459183e914790a0e14187c080170ef41df800a851317dc0978288857b04bc2cd8a6e854f161c34b40d581aa1e42151c33305650a7e0bb831c8513166c24642878b36013a142c1e30f4d0a0e4d487c884d70e0c5e241a1895e006a02ec05d034100261358008802f0c8400b427d864e15820a9c37b02a5013e251804e82a704bc0a9427991c2196c4404275806618aa139c89101f62412135c07503ee0b9424f4269807e00ec2384253819a05aa126c21f0439068601181c90341085e12c8216848f1984174424587e60f9c519424389ee100c21d843480bf151402f4155889e055202cca490b4601620d3c1450a0e069a0abc07308e503ce079851b152d03de07b8a4b02ad08e611c8630847f130c1d342398a6226b2117c40900d506c61ba837f1469035e1c381b080b3113c06b8059075a297209fc149027d072605881c88447052424d80690319086e48188fd0c92230a0a7c507070e2d0c5d5814f0131036606c809c80ef01dc0e8828d043504fe09f8022843f04fc086818e843b008c04386888437078c03b81d71072075c05d81e3105e05644104077851a01da002c36909de059c0028b3c842f02c40d084c502cd057e17f815e80ef01dc0f081e30f62086c05d87c102b21f2a107c1590f8101de10d81e30452165c10386b50d7a08743348237018e1aa41b68345028a071c05d83690b5e16ac52f819115e2043403b8023013e09cc128820f123222cc471890d10c6232c109858705fa2bba107c4f9043e0ac410b86e7088a083c2ee80f1047208bc17e8222845f0c6c4284229840e1ad40a2849f0216072c03784c30046027c0b3421791ba22a410b885a84470564450421f9186056444e421d840e1ad40a28507064e297c0c88af1021a022c011809f02ce130c24d85ed0939005e1b480168437086c1c386a9012d086e14881e303ba1fb40ee81e3047e2f3435a80c7100a1af43fa8217842607fe2b9827d0c5507b6153831c839302dc01140a588a202920b0c1e303b6204208fc38704ae0da4103802703fa02640268a7f1685009e09d810d004d004e0098161126103961098a74811b047c0c7401383da086c10b821b03da07240d6893306ea076c4088013112e26a4491857915ba2354046803d125206dc348833b0166286c0ff408d8af2235417d830711e203944384013840e02345c488d5125200f417d830711e221c400986b88437078c0f6421983fa1324086847883db07240f681ac842f075442241c9842e07240ed8811117624cc10c85bb112d086605d81591245085e0f181c8840f0da457b402180422ac20f6c90f03ba1ffc221828d111a26a447f8add0af20a3c462888d025221720e4c8ad03da072444641ed921e07743ff88ad017623fc0ac89128017) (ReplayFast.packedGroup 6 0x608f825706d2066c4128119062e1434000826a83d7110c458811d115500861af837f0d321a6c36f86d504560ac4125822d0ae215b42cc8585004107960a183cc82ff0cec0bf411d89ea04720dac1e10f9106c60f08283050906be2b9831b0ce216320d5c31f0d722d540a18663098206860b38ae7039105fe0f38bce81e703cc1a840a583660e9405283f700d2079c5d7822f158905a6066825503ca09fa0adc1af0bca05ca09ec35b03e60c2c15d4111971e174c03780928097012c0884133851a006a094c1b111660ddc471411186aa194a027c4f7009d03f627e8288804b0e1401240e9866e03a207ac4e3054d03ae188889e816b098400d4053816a0962012c31701d5006e0f1802500a600940f1801b1352027a060c1d71061027e0eb883680670d6c0f9803280bf0a8c13340598236113c02f81b48037006c01283288037009400d81e300a7075c40d401b83ae006a027c43f034100ce17e82b48037078c01284f7009e2b740608825088620dc02980590166006c418811b02d218f4193818f027e174c41984a90065006e00d81a1094618f4193824d0025016656e84f103361a442358bcf106204341a0801b0342128c31e83270026022c1fe8191043a12542498b6a80a700940f180c1104a013c56e8129102d013e01284d4806b04f414e4033887e0852012c035004a004c0e381dd03c600a4027402f828a13b4227850700b2101c1a64025805e014c012803301ea00d40db833b14360ce408d869102fe027c09681e315fa2204099829709520a0444482fd04fa212a07ac0c103c621e2017c0250066014c060803501ea046c0bf81e315fa00bc47089a911b900be348811b036e0ce419d8a1b013e04b427785f7052e1b8c14086d505f20bf40c9861f168613240e2847100be15fc0178a2510c103d60f188c31352232204fc1ef0125017e08d84ef038a11c42c7849880a7014c0f1889080a700cc0f1890513522462019c035040200960ee803303ba00940ad81e313521fea012c1dd004a00ce0f187e8804b110c060827305320d6c0ee8053006a13b40f1803302860c7c5aa84c9004a013a019c4dd0066017c25486e3058e1b5407a405383ba056a012c19104d200e2008cbab0126132406980d100e607a40c6818f155a0044012403983fa04440c7403786aa042a01ac053006e00d40f1803880a700d40f1890c807322ac2dd888a806f110c01a8039004e00a400980c1123e00dc04f805306be02f407e84f70a16078c0d589a9066106ae01388fc81fb1a6434d86df0daa17dc11688e50aca220a04fc035007200a400980270886247c01484f7017a097c374822703c6242c285405390f623344d488d2806f24bc44a89a9124100d601c803701fa06ac01a801300721ad435483390fae130c35e81b1002a13e40e5859705621b8c36a86490182078c4588159043500d622184a3002a13e426c850b00361a6436f85f700a62d540a183850d720c7c26087d70676027c01a82f280a722940298886835703f401b80390052004c25184d9017a078c099c4f9088604ca05ecb5502860c7c05e84c1022e2b940b9417f863e2b6a07ec03909e2009c07e86b50d52198c19c8bcf03ce018c17782d281fb00e401b81e30026128c01380150886027e27c84d90036013613a88b0804f2b74013813b03560132013c38703fa2eac0868027099203f201bc09f03c600dc0148905112222cc07d8918806f078c04f8013094613d422180370036246201bc0c110fe234401b88da813f00e4278809f02eb1ad435480290cc60ce40a8cbcf03ce0bbc578409f8182004c27b84a303c6232c04f8918817b2d540a1821880a71364029843b006e02f2029c8eb00a623a205ec27511ed013e027880480bf20142fb87f480730d1c0ee81e300720a64027c7e90b761fb201cc029002600e43f281e3005202f427b87fb0896030c14c87e9088616e40578403009e142c019859b0b321a6435c81430cda070c06381750486017c4ab410b85f60b5201cc23d03ba00e205ec4a3002500e601c8346813f110c00d403981820a6401c80130d6a00a404f84af058e2aac331812b04fa0a4a04fc6a906da051435a80c102fe13e40ad86490b0e1b4c36c86df0cf20ac42cb81cb021608fc136844908be118c1cc80ff03de108a01cc0c102fe0a64251844b02a22d5435c81430982132c0ad86490b0e015436c80ff0cf2117c1cc8423013e02f401c831f031505fe0f187f082b7078c4014151894608d208ec4a30035030606084df09b2136c08e815103c21e5c19b87d282a3026c08ec0c109ae0a845af811d002a135208ec0c109ae2d7c26a81eb0182135c5af823c8183030404d81e1050a078c141409b979a0cdc150817f0f3603a404d80d30d4a004c0f181e10f961eec14387c281830d1406085790cca2d7c2608325054200541c38b430c3e0bda060c3450af20cdc0eb82a101820c441898329023a128c40e80fb108504760eb83450af20ca415080c106260c4419f84f90cca2aec48380a902320cdc1b3832502b604740a8850d04fa15fc0f8863d088e142c34d861b00560e6c40e825b1061056e23d815a81830d1406785790cca2aec4838119064a03040adc15b031d03061a286650af20c9408c80cf032600e4060825d0c3e2d7c26084c306ce0424147830d033e0d0c14543458542))) (q (q (ReplayFast.packedGroup 6 0x12042cb8acf028e2e3a053c021017a01b4016828d03aa027e000881f135220fa03bc35f0712191425c826280db0004016802100ca223c03688df00ee2404013883509fe04c404f857f0b0e242405281c511f6112448b859b01960eec0fc8826813f000403688df004200b4032888f00ee240401388350196209c301862f00662ada03bc00111be0b2c48b406d800200840168065111e26a448084f1017a20d448b838109fa0c7c1c1806d0da6180436f82b10b2e051c17381e701962b7c2eb406d800201944478021005a26a4480828f10be07cc3248909014a2ae447d8441000500ee1af84e70aca029c1998246805b0004010802d00360d5401d810b11e500ee00080bd007501961468020805b000449a40218002008401680eb064a15e45af88bd116e130426b806510462d5417888a3115e21dc45f859b0f9a0d642b284fd05ea0ac2032c00103aa22ba016c06d005a027c19285790cca0bc45af84c109ae047403280770afe1a0428e407786b201dc05a813394f2092a032c0010af2019448b411d800215e44928899086e24d204fc0010042236404f85bb10f9027e00080bb02b2233a04dc32f031d01b60008021005a2d5403684c10b2e2d7c4638371013500b60008021013e15e401681d5018320fc0ac8848805b0004010809f16be135c2bc8835122e00b4480409f800200ac463409b8002236427e80cd0ae60b043738b470bba1ee418d8ae310f90186000803a80ab0004416402b80020882010c001005622bc01088a3006e22fa010c001005622bc04d802116aa22fc279805510ee26a445b820100da22e42cb8aa10c9101560d580208057000404d8021013e0154030811d00560804496803711d900ae1b880c100020d7c47a8927125a226c14b811b00550476000806100aa027c08e84fd006e1a9c442411d8002026c04f805501b30dc415082cd0079030601b80b480ef00044938a871135018602a809f013602ec5c4800100c200dc579892c80c3000403b88f480ab027c04d802102861ae45aa831f018e130427981ab0182080403685970002015449680dd112501560008371007a192418386d30db61b7c042865110e6226c030805480db2d54260831f0d72050c1c2806c8183008404d809f03562d5427984c1063e1ae40a183850fae01fc19d869102c6068c36582f301fe08442cb8055000229d449640558002112c32480550da6129436f81910ca2022c48d40b58002239c07d8884813f000448b809f11be166c05a888f04aa094a05ac001017606bc480409f8002008448b838502861ae45aa831f018e130433181a1111e09540b5859700db0794179806d06762f645e7404f8002013c48b409b800222f40008021126a026c44c8255013e13c4066816b0b2e166c479838502860c7c0f282f305ce01b40bf409f800224d404d8a9d1131026e00084fd0b7202ec5c489251256112c270831b1526100c3378335037501de0ac88e680cb240421b888e809f00d42dd888e806b000405d8159120100ae12a85b709ce159405780a7039a17142bf8621097a089423a40218002019408d802b104600840268b89103e03ec41f8849006e20ac18f8035009e1a42032c02b009a000442088230c921b4c36f82e280c303fc155831502e5013e0c9818f00ca079a015c1d5004300040268835115e065c27f80c906fa245c027888f04aa026c46f831f00421a44484844b0b0e029c48084f108d62f3c07f833b067201842718587005604e41728464804300040268835115e032448b804f0136237c18f809f000202cc56e84f1015222bc0648917009e223c04d88df063e095427f835f004204340f386870002186c13381f3169a217a010c25506fa065c59e833b06720084030c6030c4e09ec0e040218b6e01dc0108a8100c2063a04fc001015222bc4478255106a0df4064819706be16dc48087ad0aca029c2e28587054a0aa4484811b1501013e0008917115e0da40db80bb1212013c480409b86fa065c1af85b702620a5c2cd88270c12180c303860503722d1c31c827702f501de12a835f0b6e186c0f6404f89c600b2026c001003600ee0ea88468043186c14f401b922a00060f181dd003600045e6401b83c2008400d8001009a01dc04d819b0f6a027c0098507029e0b6c05c846b03ea00ec3e183a9009e1efa04fc0010042006c03b809b0f6a02ec3d384f108860e1c026847b023a1f0c05287bf02220eec147879f02b602540f9807d144101de0008021051a06c2010c00104f201dc0f0800103e2008203bc001004202ec0f0820e804307843e5401b8f3600060998000802b0e1c0498bab01a2034c26484c102ad0006221801b009a000404f87fb0fda201403b801309ea1be426e80b503a20054010811d0a160d1c25482c7036606040b281830106132c20480d8813f013400087ed02b22012000c01b00ee004c27a84dd171202ec04f811f01820c7425181d7088a000204fc01b01762e2403b8013013e06d400a844303d604740ac88fc836b006c03b8013171202ec04f81d7105e0564187409f83ae20e44868905002a111408e4001823a142c00086990dbe20a2026c919100606d400d80bb1712247c03b84f9013e242c48181ef088a01320f8c5bb050907be08f801a838715dc0e1408d863e050c01cc08d0071066e06885c081af035c04c85c100f5) (ReplayFast.packedGroup 6 0x15fc2fd820b035203fc23a839908060902062c04d0986025c0e881cb0d7a00a42cb80c3817a032401385bb05220472057c11902960422026c4f1008f02f40a880a7051a0564064403b8066019401d803302de076c06781f3008e2a2c0d74047806601340b781db019e07cc1ad840b04c2030c057861d018a011c10680d9032e0acc14b81ab037e07420cbc0cf03e6102c13080c3015e065a0dfc31f0d7a2d544ae895b002613cc434403b806601340b781db019e07cc01d4047806601340b781db019e07cc023803b807606ba023c619041200cc026816f03b6033c0f9840b04c2030c057857f008e2934149831f03da07440148015002604b416f8048832f117422d8a510492299a0b7c26100ba01b400d405f86b6017c0d4404d815e0984026803302de0d6c0cb805d021613a40df81a90bfe0214545801a837f0abc00d82bf1515065e026803302c105be026803300c90586032830703b901361308007009a03e40cb81dd0602076c03480d916aa1af427981610896016421e816e832f01342058261032e00a405a4197809a065c0cfc32d0049065e1308007031605ec225804d01f2042c0ca84e100d202f420185010b7206fa07cc021046e004a026c0af08160be413081d103e2008408c8b5f0b860b5c009804d0986130414a8193021216dc1b085650c3e067c0fb81a302ca0de40cb85c504aa03e406441f783aa073a0f8c6650065069e1818309034d057e0a3801b0316057c0d1409f813e03241bf80bc813f0dd41b8809e8333077c04b8199039907be19b809683db076c0d54003800608cc5708a2a83d7068c05e82bd031503f622580fc833329ec074413f89d617dc09986e30afe17ec0cc826480bf17fc2fe8085041a017a058c0b1027e04220f1c1b1028a16ec0db41e18176025a0eec11703b6033a0ebc0c90426068a06ec50101b9000600082e883a7000416e41cf80020b3a0e6c0010585071e0008854838b000456341c380020c120e0c0010fc106e6000879c836f00043d541b58002208a0d8c0010f6506be0008812835700043fb41a7800223020d1c00111bd068600087d883170004484417f800221120bec001102105ee000890e82eb00043f14173800220fa0b2c0011069058e00087c682af00043ad4151800224020a4c00111f5051e00088c6828b00043ef413580021f72098c0010fa1047e000881e823b0004447411b80021e8a08bc00110bd043600087ea8217000440040fb8002205207bc001100d03ae000880a81b700043f940d980022032067c0010fcd032e00087ee8193000445740c18002211a05ec001122d027e00088be81172d7c0114081800222bc0ed87ee80d300043fb81db11bd019600085f480b300041ae4049800220540ed8916802f008c0108321002e0464009829b0cca081c05881c9027e02040c540338042004c01a8033023626b422781b70d222abc05e833b016601940c3867303d216b4034849e806700040158023006a13c40108013122e05d40008021002600ac0118035122a242427888350002032c0cb8501118e223c32485bb0da61b6436d88af0c021b7c106808502fa1b34333812d0b2e15ac13680010a82231c2c384e30b6e1d6c4478859051e217c02e800301da10a40e180490066158c0e74035800200ac01180210026223c4638901122a00d4484811b00b209f402e806c806b000448a85650bd6074a015c0210026008c01586b50d5200a43318339006a13c40a8403580460084009802b00521aa419c86b5018e071c0a286bd0fae130c11f81a70b2e022c00087cd0069022e00086bd05f2215404582d280570004011802100260dcc0ea802b108e207c424809f0b76208c060803d1082046c4d68aaf0afe03dc03b882a8183000417c82fb060e20ac11d8816817b2b740c6846b016604fa05ac001111e245448080fb115d027e000809f108d029e000888f0b222452032c4ef0236113c34882690472087c0c7814903cd0176000888f09ca231a011c28d0045009e00088af11be245c072885e80470004010801300ba02ec2d380230d520db435a80c70b2e0da40db829110aa009c01ac03506b20e2432586df14c6000445f88d901b224b201ac001117a24d43078924804f00044578035122d008e010801300ba169c10380bb06d206dc06d821700460c9c2d681f70169008e0008021002604fc06d821f0322008c040806710aa009c053405d8042004c11480db0042004c1148207042e04fc24f823f04da0da459e805d148e01a40c88327036e02ec09a8064816b02d4013c1d5004d0196000863d00ca091403e8ac080cb000447d806510bd02d600088af118e245441a88df1212217c10980c90b0e2a52053c001115e20d446f885f0192288a032c07d0489017608b810d00b9009e00080c110450086013811900420c9403286650af22d7c260809b070e029a04dc065004e0c9401080cf023211ec04d40a785da2d0a016c36f00ed009e000802d118e00b4010802b0002047c013887d119e26a446b406d88321b74545402d8002029c036802d06be008405a8027017a20ac17d82d5109102f60ea806c816b000414680b511ce00dc49340b5800226a444280371135029e000831f004202f4036802d06be11ec1b980a7051a0a3c0ea884910320b6427e8307007a0e24420864b014a2ae436f8ad30ca2)) (q (ReplayFast.packedGroup 6 0x2e00680010522003400080170032006c0188001002e058c045811302460d9c0058bcf034a017c05980b480330034000801703be073405d813502e200740d28030801b00340e880330f3500360e8807b0f35000601a802300e2077c09a81cd00020d9c00e80310656017c0f1400180e205141ba81cd09e206dc1ab811b0f320c1c01e83890342192c14986df070e066c2808651001a049c59e80890a0e01ac3528000801b07340cd833b067a003403581f50172079c0a78635029a0002006c387003200340698ab503f900d60118041001600d45e74041804601c40b18041006b0d9c01a404180460574029808b003a006c020803100be0a4a029c023006b003c149402380a6008c14680bb039a01e40ef803480a702ec08b81df039a008e07c8022806b014c01a404b811e02542e7404580e6036c03780cb008a043408580fb0522012c06740738216025c0e8806f01960dc4022810d052206bc067802506b206ac180818501f501be06e804584c201140d5807301b6025c0e8831702860e1435c80c714fa01bc033c0d100cd01ce0858073035e042c07d8375054201140d58261012e1ae4063806f051e02340b0803d01b101ce0ea8174808b042c1ab809703a201cc067830101f60b540be8029008901ce1478045808a032a02dc09b0182058a029c43d02a100ee01d809700a6076c05f403b812e014c075803b00b60432029c0a903a2077402981db051a00940eb80728153014c015805b851a02c201ac039006a02140e68151016a031405480f10bd2016c05e405f870a02640fe8b43099a035201ac05f006902fe04b80cd051a02fc04040dd851a0432066c11d00760542062c1df012e002c0b340bf817e0542039c15100e60322060c09b03460bfc0a340bf82b202f2058c0cb02b203ea057c00f0f35022e0ef809700161b5a02ac05514ce02bc53540558162015453240218042004a00bc01700e300cc2bc805280db02f42cd81a280cf043c084405f80162d7a02ec067026e01c40c8404795d203b452940458b7603ea00aca151522004618f804505260c9400a8045023a061c17c8033028e017401d8151003e042c05584eb00be041c0c5801103a101161468325008e00540a38297003e002c045810b017e075c064818705f2074405e806d008a05b42cb80130c4e292431781790315011e0d18015831200540238068802b07c4019802116be15e400984c30982014c1568014808f074405f81db0092030401b80130d6a00a40638081008e07fa060c1db064a036a05fc3250066077202ac3e700a901f603e8054816f129402a40b187ba0152057c3d500a902961f68054803b006400e40a1914e04a204dc1a7013501fe220805480a7014c03f807b82321b5c00581d500f501fe01080130cca1ad4014807e80a7014c02c89a9005502761dd80548137296c17d8798812b0c644d540858192077c0d8407b80f615e4332809b02fe02bc060836102e615945af84d7015205940e082c90c8206d414781ce80f7047c0e88119004205fc0f880b7016101be06580fb01ba043202ac1490c7a076c02a80f701f200ca02ac1df0261007600e836701d2241c07040478356084c06540318f36025c0f78047070e00c41ac81df0332296c283814517a60b5414781c28063068c005816300aa1b5c091814f017a06b401880fc808f01bc0e681df008d01be04b81ef0f360784074832b02e2078c0ef811d019202f401c82550ae605ac0f585970026141c03d809d00de127a039c2c50179014e029811c80db0124034828d01ca0202030c0d903b6062a029c1db021901160d180bd0192166c53a402b82a2076c075401f803e04d4022801b00560162022c01b00b203e40304039819a032200fc1df0035005611181c8801f0e1c005801b001e00cc354810b02f6007c0298151015a10f40468045017a068c096859b0126005401c80d101a616b4039818d017e29c2022c43d080602b42758195070e1aa40bd814706be16dc04680bd034601b414b837b0b36011417084490c6e17ec10581a90c1a105a029c01f0036003c019810b09d606541c386a902f606740a385b7011a02f40d18297002204b40a0813b00da011422481e901a207ec050805316860dac14784cd01e60a2a036c28f038d00461c38010808b166c1bd84fb05c218dc31d8639037619fc37284910862163200fc1470036062c2c3800f0066042c275835f051e0a340a38107023a0174055805f05d617fc2fe8085041a05dc15c400f812e003c146811d028e058c35e817b008a062c1c3800b00360a3c0ad811700ba01e40368151014a05240888095003d011600d8587020603d433d828d051e177c08e813d022d003e0b18147001e057c0b181a302f604bc00d80bd02a6166c31b863b041619fc02280a502a21064062404582f613ec0a481d3091d003e005814f001e003406f844f03ea0494022847081bf057c0b140c5851a0472026c09716aa0742005c04d03a2130404b8b5503460314085801b0296062c00580df015604741488117051a032410981ff0179002e26084d702f6112c5aa81a306c606540ab84fb017a17dc2cd81330dc61b942c085830bf61b5409c85db035208b4202855f020a040422d800b0915052e02681d10982025c5aa81a3018a05ec08584d7003613b40a880bd015a0d8c2fb81330dc6) (q (ReplayFast.packedGroup 5 0x114008800907fe06cc1fe8251075605445828003015a03bc0738a1317960052004c005002600340b28001012e00440058007001e045c03e801b00ea002400e401b800a004c08b807d001a059400080970022005c0058007001e075c5178a2d014a28aa00cc05d15d62bb400c80a515d100660238ae904e209bc07382311512020c37940078002164c19280070242080c4d78795007500360de800c800b0014009c01303be076c00f80330089004e01081db001a03e40224005801600141918593004229641278b56800b00340058005002600bc14880a68027001400b801300da00cc00c8044800b005c0d18147000a006a010c1ef00150066007801703b6030a002c2d10042011402d800b0b6e007c1af829703be003c05e80850142006456b8013000a028c08e807f02d100860ec801f804206e400b8145003e296c0e68163001613b401181b700621e6402d802d006e076c2bf8013008a2d042838115024a035c0f1402383c20732010c1bd0f35007600c817b013a28e200cc0bd0ae6032200bc00b02aa005c0a1831f011a1ae45aa8191031e132426084cb04d2018c01080ff0092027c04080190bf201140ed805909d6010c05680ab0056047414881810121005e04b8001051e021400b81cd0176078a00bc1df009d002e005801d028e005c0ef8798803b005c01181630316003400e86bd0026006c07a86750c4a025c000828f017a0a440648a1d0239008e0068017012e077c00081cd03c20a3c0f1401d802e002c00f801d0046071402d81df051a068452d81b70b0e01da011c08503be06845798a5a803b007c1af800b002e016c0c580bd0346058c2c3837b052e040c15b862d0c4a19b405780c9007215cc18d87b902a2078408e4017801600cc022800d00c201240ed8017001e050c35c80330cc62aac095831f031d00662b9804d09e61b7c31282c102da165c10881e4802f00cc00b81dd008a076c032801f00d2071c14b800f02f203240eb8a6d0c59005e019804503b60194148811d01560bac2fc8625008a076c148811d051e2874064400b802e0a3c005804503b6006408e80490b76032200bc00b008a076c04b8049001a07740cf8017002601b4013800b012e01240308059008a003400c819f00d2076c0ee801700260c94036811d01560074011802505ee038a012c32506c6012c09f402382760e1c19283191746015c01181830096014414580d101320814043803f00aa02dc04e8b1e8047064c41e8230803b0e1c04980d300cd00660058097001a0a4400c828d004900660058097001a0a440ee804503b6012400b801300da0a340134017805200e406481d703fd) (ReplayFast.packedGroup 1 0xb000a004c08b800d02ca005c0008097000e071c00781d7000600641494003800a004c08b800d02ca005c0058001012e001c00781d7038e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18942 : (runProg 6 (evenMask 217) (s18942,get4 s18942 0) p18942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h80 h88 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s18942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5143 u96 96) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,(R Z6648 u108 108),Z925,Z925⟩,Z1871,Z3460⟩,⟨⟨Z175,(R Z5443 u96 96),Z175,Z175⟩,⟨(R Z1173 u24 24),Z7042,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2197,Z3722⟩,⟨⟨Z466,(R (R Z5720 u96 96) u112 112),Z466,Z466⟩,⟨Z1418,(R (R Z7706 u104 104) u116 116),Z1418,Z1418⟩,(R u45 (R u39 Z2396 39) 45),(R Z4170 u112 112)⟩,⟨⟨Z585,Z6164,Z585,Z585⟩,(R u29 Z1569 29),Z2952,(R Z4674 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5224 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z6797,Z979,Z979⟩,(R (R Z1971 u104 104) u118 118),Z3533⟩,⟨⟨(R u65 Z226 65),(R Z5521 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z7150 u104 104),Z1307,Z1307⟩,(R Z2240 u108 108),Z3763⟩,⟨⟨Z501,(R Z5801 u127 127),Z501,Z501⟩,⟨Z1453,(R Z7789 u118 118),Z1453,Z1453⟩,Z2522,(R Z4294 u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6272 u116 116),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1735,(R u124 Z3029 124),Z4946⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5293 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z6863 u108 108) u116 116),Z1005,Z1005⟩,(R u39 (R u8 Z2037 8) 39),Z3585⟩,⟨⟨(R Z296 u72 72),(R Z5593 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,(R Z7345 u104 104),Z1349,Z1349⟩,(R u109 Z2313 109),Z3848⟩,⟨⟨Z543,Z5980,Z543,Z543⟩,(R u93 Z1488 93),(R u49 Z2586 49),(R Z4452 u112 112)⟩,⟨⟨Z750,Z6440,Z750,Z750⟩,Z1789,(R Z3180 u64 64),(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5371 u96 96) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R Z6988 u119 119),Z1095,Z1095⟩,Z2158,Z3647⟩,⟨⟨(R u8 Z357 8),(R (R Z5661 u96 96) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1383,(R (R Z7542 u104 104) u119 119),Z1383,Z1383⟩,(R u45 Z2334 45),Z3881⟩,⟨⟨Z568,Z6064,Z568,Z568⟩,(R u29 Z1509 29),(R (R Z2731 u118 118) u119 119),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z6556 u119 119),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,Z1828,Z3351,(R Z5062 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5158,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,(R Z6668 u116 116),Z931,Z931⟩,(R u109 Z1906 109),Z3465⟩,⟨⟨Z183,(R Z5454 u96 96),Z183,Z183⟩,⟨(R u88 Z1182 88),Z7084,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2209,Z3732⟩,⟨⟨Z481,(R (R Z5733 u96 96) u112 112),Z481,Z481⟩,⟨Z1425,(R Z7710 u104 104),Z1425,Z1425⟩,(R u16 Z2453 16),Z4203⟩,⟨⟨Z605,(R Z6204 u104 104),Z605,Z605⟩,(R (R Z1628 u24 24) u64 64),(R Z2970 u60 60),(R (R Z4703 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5247 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z6809,Z985,Z985⟩,(R u39 Z1980 39),Z3540⟩,⟨⟨Z247,(R Z5533 u96 96),Z247,Z247⟩,⟨Z1317,(R Z7167 u119 119),Z1317,Z1317⟩,Z2247,Z3773⟩,⟨⟨Z509,(R Z5838 u112 112),Z509,Z509⟩,⟨(R u29 Z1469 29),(R (R Z7800 u104 104) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2526 49),(R Z4350 u112 112)⟩,⟨⟨Z696,(R Z6369 u104 104),Z696,Z696⟩,Z1751,(R Z3051 u127 127),Z4959⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5306 u112 112) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1021 88),(R Z6924 u104 104),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z2083,Z3613⟩,⟨⟨(R u8 Z308 8),(R (R Z5606 u96 96) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1356,Z7490,Z1356,Z1356⟩,(R u109 Z2318 109),Z3856⟩,⟨⟨Z547,(R Z6000 u104 104),Z547,Z547⟩,(R u93 Z1493 93),(R u49 Z2591 49),(R Z4495 u112 112)⟩,⟨⟨(R Z772 u80 80),(R Z6504 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1814 u103 103),(R Z3232 u64 64),(R (R Z5010 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5376,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),(R Z7001 u104 104),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2171,Z3677⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5678 u126 126),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1396,(R Z7580 u104 104),Z1396,Z1396⟩,(R u45 Z2338 45),Z3885⟩,⟨⟨(R u16 Z572 16),(R Z6084 u118 118),(R u16 Z572 16),(R u16 Z572 16)⟩,(R u93 Z1534 93),(R Z2757 u56 56),(R (R Z4550 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6580 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1833,Z3392,(R Z5091 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5178 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z6704,Z936,Z936⟩,Z1940,Z3500⟩,⟨⟨(R Z190 u72 72),(R (R Z5463 u96 96) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z7096,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2215,Z3738⟩,⟨⟨Z489,(R (R Z5741 u96 96) u126 126),Z489,Z489⟩,⟨(R Z1438 u60 60),(R Z7735 u116 116),(R Z1438 u60 60),(R Z1438 u60 60)⟩,(R u49 Z2493 49),Z4215⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6224,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u49 (R u1 Z1679 1) 49),(R u124 Z2987 124),Z4904⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5261 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R Z6833 u116 116),Z991,Z991⟩,(R u39 Z1989 39),Z3566⟩,⟨⟨Z281,(R (R Z5540 u96 96) u126 126),Z281,Z281⟩,⟨Z1327,(R Z7257 u104 104),Z1327,Z1327⟩,Z2255,Z3797⟩,⟨⟨Z531,(R (R Z5855 u112 112) u126 126),Z531,Z531⟩,⟨(R u29 Z1475 29),(R (R Z7810 u104 104) u118 118),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2556 113),(R Z4403 u112 112)⟩,⟨⟨Z717,Z6408,Z717,Z717⟩,Z1760,(R u128 (R u124 Z3091 124) 128),(R Z4968 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5329 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1032 88),(R Z6952 u108 108),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u109 Z2116 109),Z3620⟩,⟨⟨Z340,(R Z5624 u127 127),Z340,Z340⟩,⟨Z1360,(R Z7514 u104 104),Z1360,Z1360⟩,(R u109 Z2323 109),Z3868⟩,⟨⟨Z555,(R Z6016 u119 119),Z555,Z555⟩,(R u93 Z1499 93),(R (R Z2649 u56 56) u60 60),(R Z4520 u96 96)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z6520 u119 119),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,Z1819,Z3317,(R Z5016 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5403 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1135 88),(R Z7014 u104 104),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2184 u108 108),Z3684⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z5693 u112 112),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1408,(R Z7597 u104 104),Z1408,Z1408⟩,(R u109 Z2364 109),(R Z4080 u96 96)⟩,⟨⟨(R u16 Z577 16),Z6120,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u29 Z1555 29),Z2805,(R Z4572 u112 112)⟩,⟨⟨Z883,(R (R Z6608 u104 104) u116 116),Z883,Z883⟩,Z1837,Z3417,(R Z5116 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5203 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z6766,Z960,Z960⟩,Z1948,Z3527⟩,⟨⟨Z194,(R (R Z5501 u112 112) u126 126),Z194,Z194⟩,⟨(R u93 Z1281 93),(R Z7122 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2236 u108 108),Z3758⟩,⟨⟨Z497,(R (R (R Z5752 u96 96) u126 126) u127 127),Z497,Z497⟩,⟨(R u124 Z1443 124),(R Z7761 u118 118),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2508 113),(R Z4236 u112 112)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6256,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1712,Z3011,(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5267 u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R Z6852 u119 119),Z998,Z998⟩,(R u39 Z2002 39),Z3575⟩,⟨⟨Z291,(R Z5567 u112 112),Z291,Z291⟩,⟨Z1332,(R Z7285 u118 118),Z1332,Z1332⟩,(R u45 Z2301 45),Z3813⟩,⟨⟨Z537,Z5956,Z537,Z537⟩,⟨(R u93 Z1484 93),(R (R Z7835 u116 116) u118 118),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2576 49),(R Z4428 u96 96)⟩,⟨⟨(R Z721 u80 80),(R Z6424 u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1765,(R u45 (R u29 Z3121 29) 45),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5358 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z6983,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2151,Z3637⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5646 u112 112) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,(R Z7531 u104 104),Z1370,Z1370⟩,(R u45 Z2330 45),Z3876⟩,⟨⟨Z562,Z6052,Z562,Z562⟩,(R u29 Z1504 29),(R (R Z2653 u56 56) u60 60),(R Z4532 u96 96)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z6540 u104 104),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,Z1823,Z3326,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5432 u96 96),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1167,(R Z7019 u108 108),Z1167,Z1167⟩,(R Z2188 u108 108),Z3710⟩,⟨⟨(R u65 Z440 65),(R Z5710 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z7625 u118 118),Z1413,Z1413⟩,(R u45 Z2385 45),(R Z4145 u96 96)⟩,⟨⟨Z581,(R Z6148 u116 116),Z581,Z581⟩,(R u29 Z1565 29),Z2916,Z4652⟩,⟨⟨Z907,(R (R Z6632 u108 108) u116 116),Z907,Z907⟩,(R (R Z1867 u104 104) u116 116),Z3451,(R Z5138 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5146 u96 96) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z6656 u116 116) u118 118),Z926,Z926⟩,(R u45 (R u39 Z1873 39) 45),Z3462⟩,⟨⟨Z176,Z5447,Z176,Z176⟩,⟨(R u88 Z1177 88),(R Z7045 u104 104),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2198,Z3725⟩,⟨⟨Z475,(R (R Z5723 u96 96) u126 126),Z475,Z475⟩,⟨Z1419,(R (R Z7707 u104 104) u118 118),Z1419,Z1419⟩,(R u45 (R u39 Z2397 39) 45),(R Z4171 u112 112)⟩,⟨⟨Z593,Z6184,Z593,Z593⟩,(R u93 Z1590 93),Z2963,(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5230 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z6798 u104 104),Z980,Z980⟩,(R Z1972 u104 104),Z3534⟩,⟨⟨(R u65 Z227 65),(R Z5527 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R (R Z7154 u108 108) u119 119),Z1309,Z1309⟩,Z2243,Z3767⟩,⟨⟨Z502,(R Z5802 u112 112),Z502,Z502⟩,⟨(R u124 Z1454 124),(R (R (R Z7797 u104 104) u108 108) u116 116),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2523 49),(R Z4296 u112 112)⟩,⟨⟨(R u16 Z682 16),(R Z6280 u119 119),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1736,(R u124 Z3033 124),(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5296 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R Z6876 u118 118),Z1009,Z1009⟩,(R u39 (R u8 Z2039 8) 39),Z3589⟩,⟨⟨(R Z297 u72 72),(R Z5599 u96 96),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1353,(R Z7362 u104 104),Z1353,Z1353⟩,(R u109 Z2314 109),Z3850⟩,⟨⟨Z544,Z5988,Z544,Z544⟩,(R u93 Z1489 93),(R u49 Z2588 49),(R Z4470 u96 96)⟩,⟨⟨Z767,Z6444,Z767,Z767⟩,Z1800,(R Z3181 u64 64),(R Z5005 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5372 u96 96) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z6989,Z1102,Z1102⟩,Z2159,Z3649⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5662 u96 96) u127 127),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1386,(R Z7543 u104 104),Z1386,Z1386⟩,(R u45 Z2335 45),Z3882⟩,⟨⟨Z569,Z6068,Z569,Z569⟩,(R u29 Z1510 29),Z2752,(R (R Z4546 u96 96) u126 126)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z6564,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z1829,Z3352,(R Z5068 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5160 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R Z6676 u118 118) u119 119),Z932,Z932⟩,Z1924,Z3467⟩,⟨⟨Z187,(R Z5457 u96 96),Z187,Z187⟩,⟨(R Z1200 u119 119),(R Z7087 u104 104),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2210,Z3733⟩,⟨⟨Z483,(R (R Z5736 u96 96) u126 126),Z483,Z483⟩,⟨Z1427,(R Z7725 u118 118),Z1427,Z1427⟩,(R Z2456 u64 64),(R Z4210 u96 96)⟩,⟨⟨(R Z612 u80 80),(R Z6208 u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z2975 124),(R (R Z4704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5253 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z6810 u104 104),Z986,Z986⟩,(R u39 Z1983 39),Z3543⟩,⟨⟨(R u8 Z261 8),(R Z5535 u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1321,(R Z7207 u104 104),Z1321,Z1321⟩,Z2249,Z3793⟩,⟨⟨Z510,(R (R Z5845 u112 112) u126 126),Z510,Z510⟩,⟨(R u29 Z1470 29),(R (R (R Z7803 u104 104) u116 116) u118 118),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2527 49),(R Z4351 u112 112)⟩,⟨⟨Z714,(R Z6370 u104 104),Z714,Z714⟩,Z1753,(R u128 (R u124 Z3079 124) 128),(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5316 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z6925 u108 108),Z1023,Z1023⟩,(R u45 Z2084 45),Z3614⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5607 u96 96) u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1357,(R Z7493 u104 104),Z1357,Z1357⟩,(R u109 Z2319 109),Z3857⟩,⟨⟨Z548,(R Z6004 u108 108),Z548,Z548⟩,(R u93 Z1495 93),(R u113 Z2615 113),(R Z4496 u112 112)⟩,⟨⟨(R Z773 u80 80),(R Z6508 u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1815,(R Z3234 u64 64),(R (R Z5011 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5380 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),(R Z7002 u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2179,Z3679⟩,⟨⟨(R u8 Z366 8),(R Z5679 u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1402,(R Z7581 u108 108),Z1402,Z1402⟩,(R u45 Z2339 45),Z3886⟩,⟨⟨Z573,(R Z6088 u119 119),Z573,Z573⟩,(R (R Z1552 u96 96) u126 126),(R u39 Z2801 39),(R (R Z4551 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6584 u118 118),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1834,Z3395,(R Z5097 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5185 u112 112) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z6718,Z941,Z941⟩,Z1943,Z3503⟩,⟨⟨Z191,(R Z5489 u112 112),Z191,Z191⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z7100 u108 108),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,Z2230,Z3739⟩,⟨⟨Z491,(R (R Z5742 u96 96) u127 127),Z491,Z491⟩,⟨(R Z1439 u60 60),(R (R Z7741 u104 104) u108 108),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u49 Z2496 49),Z4219⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6228,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z2988 124),(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5262 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R Z6840 u104 104),Z992,Z992⟩,(R u39 Z1996 39),Z3570⟩,⟨⟨Z282,(R (R Z5541 u96 96) u127 127),Z282,Z282⟩,⟨Z1328,(R (R Z7265 u104 104) u108 108),Z1328,Z1328⟩,(R Z2266 u60 60),Z3799⟩,⟨⟨Z533,(R (R Z5856 u112 112) u127 127),Z533,Z533⟩,⟨(R u29 Z1477 29),(R (R Z7812 u104 104) u119 119),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2557 113),Z4422⟩,⟨⟨(R Z718 u80 80),Z6412,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1761,(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5342,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),Z6960,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u109 Z2122 109),Z3632⟩,⟨⟨Z343,(R Z5636 u126 126),Z343,Z343⟩,⟨Z1362,(R Z7515 u108 108),Z1362,Z1362⟩,(R u109 Z2325 109),Z3873⟩,⟨⟨Z556,Z6020,Z556,Z556⟩,Z1500,(R (R Z2650 u56 56) u60 60),(R Z4527 u96 96)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z6524,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,Z1820,Z3318,Z5022⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5411 u112 112) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u118 118),(R (R Z7016 u108 108) u116 116),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z2185 u108 108),Z3688⟩,⟨⟨(R u1 Z408 1),(R (R Z5700 u112 112) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R (R Z7605 u104 104) u108 108),Z1409,Z1409⟩,Z2382,(R Z4102 u112 112)⟩,⟨⟨(R u16 Z578 16),Z6128,(R u16 Z578 16),(R u16 Z578 16)⟩,(R u29 Z1556 29),(R u39 Z2807 39),Z4595⟩,⟨⟨Z894,(R (R Z6612 u104 104) u118 118),Z894,Z894⟩,Z1838,Z3422,(R Z5122 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5211 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z6770,Z962,Z962⟩,Z1949,Z3528⟩,⟨⟨(R u1 Z206 1),(R (R Z5502 u112 112) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),(R Z7124 u119 119),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2237 u108 108),Z3759⟩,⟨⟨Z498,(R (R Z5782 u112 112) u127 127),Z498,Z498⟩,⟨Z1447,(R (R Z7769 u104 104) u108 108),Z1447,Z1447⟩,(R u113 Z2512 113),Z4262⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6260,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1723,Z3018,(R Z4926 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5271,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z6856 u104 104) u108 108),Z999,Z999⟩,(R u39 Z2032 39),Z3578⟩,⟨⟨Z293,(R Z5572 u112 112),Z293,Z293⟩,⟨Z1333,(R Z7312 u104 104),Z1333,Z1333⟩,(R u45 Z2305 45),Z3823⟩,⟨⟨Z539,Z5960,Z539,Z539⟩,⟨(R u93 Z1485 93),(R Z7846 u118 118),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2577 49),Z4435⟩,⟨⟨Z722,(R Z6428 u116 116),Z722,Z722⟩,(R u39 Z1770 39),(R u45 (R u29 Z3124 29) 45),(R Z4991 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5364 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z6984 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2152,Z3639⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5652 u126 126) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1374,(R (R Z7539 u104 104) u108 108),Z1374,Z1374⟩,(R u45 Z2331 45),Z3877⟩,⟨⟨Z564,Z6057,Z564,Z564⟩,(R u29 Z1505 29),(R (R Z2654 u56 56) u60 60),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z6544 u108 108),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,Z1824,Z3333,(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5436,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1169 u24 24),(R (R Z7022 u116 116) u118 118),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2189,Z3715⟩,⟨⟨(R u65 Z447 65),(R (R Z5712 u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z7689 u104 104),Z1414,Z1414⟩,(R u45 (R u39 Z2393 39) 45),(R Z4146 u96 96)⟩,⟨⟨(R u16 Z582 16),(R Z6152 u118 118),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u29 Z1566 29),(R u113 Z2927 113),(R Z4654 u112 112)⟩,⟨⟨Z920,(R (R Z6636 u108 108) u118 118),Z920,Z920⟩,(R (R Z1868 u108 108) u116 116),Z3452,(R Z5139 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5147 u96 96) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R (R Z6660 u116 116) u119 119),Z927,Z927⟩,(R u45 (R u39 Z1886 39) 45),Z3463⟩,⟨⟨Z177,(R Z5449 u112 112),Z177,Z177⟩,⟨(R u88 Z1179 88),(R Z7046 u108 108),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2199,Z3726⟩,⟨⟨Z477,(R (R Z5724 u96 96) u127 127),Z477,Z477⟩,⟨Z1421,(R (R Z7708 u104 104) u119 119),Z1421,Z1421⟩,(R u45 Z2398 45),(R Z4172 u112 112)⟩,⟨⟨Z594,Z6192,Z594,Z594⟩,(R u93 Z1591 93),Z2964,(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5236 u96 96),Z35,Z35⟩,⟨Z983,(R Z6800 u116 116),Z983,Z983⟩,(R (R Z1974 u104 104) u118 118),Z3536⟩,⟨⟨(R u65 Z233 65),(R Z5530 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R Z7156 u108 108),Z1311,Z1311⟩,Z2244,Z3769⟩,⟨⟨Z503,(R (R Z5809 u112 112) u126 126),Z503,Z503⟩,⟨(R u124 Z1455 124),(R (R (R Z7798 u104 104) u108 108) u118 118),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2524 49),(R Z4326 u96 96)⟩,⟨⟨(R u16 Z683 16),Z6284,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1749,(R u124 Z3034 124),Z4953⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5298 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1016 88),(R Z6909 u104 104),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u8 Z2045 8),Z3591⟩,⟨⟨(R Z299 u72 72),(R Z5602 u96 96),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,(R (R Z7371 u104 104) u116 116),Z1354,Z1354⟩,(R u109 Z2315 109),Z3854⟩,⟨⟨Z545,Z5992,Z545,Z545⟩,(R u93 Z1490 93),(R u49 Z2589 49),(R Z4472 u96 96)⟩,⟨⟨Z768,Z6496,Z768,Z768⟩,(R Z1812 u103 103),(R Z3182 u64 64),(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5373,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z6992,Z1114,Z1114⟩,Z2161,Z3672⟩,⟨⟨(R u8 Z360 8),Z5673,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1394,(R Z7544 u104 104),Z1394,Z1394⟩,(R u45 Z2336 45),Z3883⟩,⟨⟨(R u16 Z570 16),(R Z6072 u104 104),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u93 Z1531 93),Z2754,(R (R Z4547 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6572 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1830,Z3357,(R Z5077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5173 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z6680 u118 118),Z933,Z933⟩,Z1936,Z3489⟩,⟨⟨(R Z188 u72 72),(R Z5458 u96 96),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z7088 u108 108),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2212,Z3735⟩,⟨⟨Z486,(R (R Z5737 u96 96) u127 127),Z486,Z486⟩,⟨Z1430,(R Z7733 u104 104),Z1430,Z1430⟩,(R u49 Z2490 49),(R Z4211 u96 96)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6212 u116 116),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z2976 124),(R (R Z4706 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5258 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,(R Z6811 u108 108),Z988,Z988⟩,(R u39 Z1984 39),Z3563⟩,⟨⟨(R u8 Z262 8),(R Z5536 u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1322,(R Z7219 u104 104),Z1322,Z1322⟩,Z2251,Z3794⟩,⟨⟨Z512,(R (R Z5846 u112 112) u127 127),Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z7805 u104 104) u116 116),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2528 49),(R Z4378 u96 96)⟩,⟨⟨Z715,(R Z6371 u104 104),Z715,Z715⟩,Z1755,(R u124 Z3082 124),(R Z4964 u126 126)⟩⟩,⟨⟨⟨Z88,Z5317,Z88,Z88⟩,⟨(R u88 Z1026 88),Z6948,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u45 Z2095 45),Z3615⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5618,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1358,(R Z7495 u116 116),Z1358,Z1358⟩,(R u109 Z2320 109),Z3861⟩,⟨⟨Z550,(R Z6008 u116 116),Z550,Z550⟩,(R u93 Z1496 93),(R u113 Z2616 113),(R Z4515 u96 96)⟩,⟨⟨(R Z774 u80 80),(R Z6512 u116 116),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1817 u103 103),(R Z3235 u64 64),Z5014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5383,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),(R (R Z7009 u104 104) u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2182,Z3680⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z5688 u112 112),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1406,(R Z7582 u116 116),Z1406,Z1406⟩,(R u109 Z2360 109),(R Z4078 u96 96)⟩,⟨⟨Z574,Z6092,Z574,Z574⟩,Z1553,Z2802,(R (R Z4552 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6588 u119 119),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1835,Z3410,(R Z5104 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5186 u112 112) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z6735,Z958,Z958⟩,Z1945,Z3505⟩,⟨⟨(R Z192 u72 72),(R Z5493 u127 127),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1254,Z7104,Z1254,Z1254⟩,Z2233,Z3741⟩,⟨⟨Z492,(R (R (R Z5745 u96 96) u112 112) u126 126),Z492,Z492⟩,⟨Z1441,(R (R Z7742 u104 104) u116 116),Z1441,Z1441⟩,(R u49 Z2505 49),(R Z4234 u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6244,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2997 u126 126),Z4911⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5263 u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R Z6841 u108 108),Z993,Z993⟩,(R u39 Z1999 39),Z3572⟩,⟨⟨Z283,Z5545,Z283,Z283⟩,⟨Z1329,(R (R Z7266 u104 104) u116 116),Z1329,Z1329⟩,(R Z2267 u60 60),Z3800⟩,⟨⟨Z534,(R (R (R Z5868 u112 112) u126 126) u127 127),Z534,Z534⟩,⟨(R u29 Z1480 29),(R (R Z7813 u104 104) u119 119),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u113 Z2558 113),(R Z4426 u96 96)⟩,⟨⟨(R Z719 u80 80),Z6416,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1762,Z3105,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5347 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R Z6963 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2136,Z3633⟩,⟨⟨(R Z347 u72 72),(R Z5638 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,(R Z7516 u116 116),Z1368,Z1368⟩,(R u109 Z2328 109),Z3874⟩,⟨⟨Z557,Z6024,Z557,Z557⟩,(R u29 Z1501 29),(R Z2651 u56 56),(R Z4528 u96 96)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z6528,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,Z1821,Z3324,(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5420 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z7017 u108 108) u118 118),Z1148,Z1148⟩,(R Z2186 u108 108),Z3707⟩,⟨⟨Z429,(R (R Z5701 u112 112) u127 127),Z429,Z429⟩,⟨Z1410,(R (R Z7606 u104 104) u116 116),Z1410,Z1410⟩,(R u45 Z2383 45),(R Z4103 u112 112)⟩,⟨⟨Z579,Z6132,Z579,Z579⟩,(R u29 Z1557 29),(R u49 Z2895 49),(R Z4602 u112 112)⟩,⟨⟨Z905,(R (R Z6616 u104 104) u119 119),Z905,Z905⟩,Z1848,Z3427,(R Z5127 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5215,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,Z6793,Z967,Z967⟩,Z1957,Z3530⟩,⟨⟨(R u1 Z207 1),(R Z5510 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R Z7138 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2238 u108 108),Z3761⟩,⟨⟨Z499,(R Z5797 u112 112),Z499,Z499⟩,⟨(R u124 Z1448 124),(R (R Z7770 u104 104) u116 116),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2514 113),Z4266⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6264 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1729,(R Z3023 u60 60),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5272 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R Z6857 u104 104) u116 116),Z1003,Z1003⟩,(R u39 (R u8 Z2034 8) 39),Z3581⟩,⟨⟨(R Z294 u72 72),(R (R Z5579 u112 112) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,Z7323,Z1347,Z1347⟩,(R u45 Z2310 45),Z3830⟩,⟨⟨Z541,Z5964,Z541,Z541⟩,(R u93 Z1486 93),(R u49 Z2578 49),(R Z4450 u112 112)⟩,⟨⟨Z724,(R Z6432 u118 118),Z724,Z724⟩,(R u39 Z1782 39),(R u109 (R u93 Z3150 93) 109),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5367 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z6985 u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2156,Z3641⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5654 u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1377,(R (R Z7540 u104 104) u116 116),Z1377,Z1377⟩,(R u45 Z2332 45),Z3878⟩,⟨⟨Z565,Z6059,Z565,Z565⟩,(R u29 Z1506 29),(R u49 Z2682 49),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z6548 u116 116),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,Z1826,Z3335,(R (R Z5049 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5438 u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1171 u24 24),(R Z7028 u118 118),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2193,Z3716⟩,⟨⟨Z455,(R Z5718 u96 96),Z455,Z455⟩,⟨Z1415,(R Z7697 u104 104),Z1415,Z1415⟩,(R u45 Z2394 45),(R Z4147 u96 96)⟩,⟨⟨(R u16 Z583 16),(R Z6154 u119 119),(R u16 Z583 16),(R u16 Z583 16)⟩,(R u29 Z1567 29),(R u113 Z2933 113),(R Z4655 u112 112)⟩,⟨⟨Z923,(R (R Z6640 u108 108) u119 119),Z923,Z923⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3454,(R Z5141 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5152 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,(R Z6664 u116 116),Z930,Z930⟩,(R u109 Z1905 109),Z3464⟩,⟨⟨Z182,(R Z5452 u126 126),Z182,Z182⟩,⟨(R u88 Z1180 88),(R Z7060 u104 104),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2205,Z3729⟩,⟨⟨Z478,(R Z5732 u96 96),Z478,Z478⟩,⟨Z1424,(R Z7709 u104 104),Z1424,Z1424⟩,(R u109 Z2421 109),Z4195⟩,⟨⟨Z599,Z6200,Z599,Z599⟩,(R u93 Z1593 93),Z2965,(R (R Z4702 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5242 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z6807,Z984,Z984⟩,(R Z1975 u118 118),Z3538⟩,⟨⟨Z244,(R Z5531 u127 127),Z244,Z244⟩,⟨Z1315,(R Z7165 u118 118),Z1315,Z1315⟩,Z2246,Z3771⟩,⟨⟨Z504,(R (R Z5810 u112 112) u127 127),Z504,Z504⟩,⟨(R u124 Z1459 124),(R (R (R Z7799 u104 104) u108 108) u119 119),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2525 49),(R Z4327 u96 96)⟩,⟨⟨(R u16 Z684 16),Z6288,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1750,(R u124 Z3035 124),(R Z4955 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5305 u112 112) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1020 88),Z6921,(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u8 Z2048 8),Z3595⟩,⟨⟨Z300,(R (R Z5603 u96 96) u112 112),Z300,Z300⟩,⟨Z1355,(R Z7390 u118 118),Z1355,Z1355⟩,(R u109 Z2316 109),Z3855⟩,⟨⟨Z546,Z5996,Z546,Z546⟩,(R u93 Z1492 93),(R u49 Z2590 49),(R Z4494 u112 112)⟩,⟨⟨(R Z771 u80 80),Z6500,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1813 u103 103),Z3183,(R (R Z5007 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),(R Z6994 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2170,Z3675⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5675 u112 112),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1395,(R Z7559 u118 118),Z1395,Z1395⟩,(R u45 Z2337 45),Z3884⟩,⟨⟨(R u16 Z571 16),(R Z6080 u116 116),(R u16 Z571 16),(R u16 Z571 16)⟩,(R u93 Z1532 93),(R Z2755 u56 56),(R (R Z4548 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6576 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1832,Z3359,(R Z5083 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5176 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R Z6696 u119 119),Z934,Z934⟩,Z1937,Z3498⟩,⟨⟨(R Z189 u72 72),(R (R Z5459 u96 96) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z7091 u119 119),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2214,Z3737⟩,⟨⟨Z488,(R (R Z5738 u96 96) u112 112),Z488,Z488⟩,⟨(R Z1437 u60 60),(R Z7734 u108 108),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u49 Z2492 49),(R Z4212 u96 96)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z6220 u119 119),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u49 (R u1 Z1678 1) 49),(R u124 Z2986 124),(R (R Z4707 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5259 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z6812 u116 116),Z989,Z989⟩,(R u39 Z1987 39),Z3564⟩,⟨⟨(R u8 Z263 8),(R (R Z5537 u96 96) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1323,(R Z7240 u104 104),Z1323,Z1323⟩,Z2253,Z3795⟩,⟨⟨Z522,(R (R Z5852 u126 126) u127 127),Z522,Z522⟩,⟨(R u29 Z1474 29),(R (R Z7809 u104 104) u118 118),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2530 49),(R Z4402 u112 112)⟩,⟨⟨Z716,(R Z6372 u104 104),Z716,Z716⟩,Z1756,(R u128 (R u124 Z3085 124) 128),Z4966⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5320,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1027 88),(R Z6951 u104 104),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2110 109),Z3619⟩,⟨⟨(R u39 Z320 39),(R Z5620 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1359,Z7513,Z1359,Z1359⟩,(R u109 Z2322 109),Z3866⟩,⟨⟨Z551,(R Z6012 u118 118),Z551,Z551⟩,(R u93 Z1498 93),(R u113 Z2617 113),(R Z4519 u96 96)⟩,⟨⟨Z776,(R Z6516 u118 118),Z776,Z776⟩,Z1818,Z3237,Z5015⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5401 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),(R (R Z7010 u104 104) u116 116),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R Z2183 u108 108),Z3682⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5691 u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1407,Z7585,Z1407,Z1407⟩,(R u109 Z2362 109),(R Z4079 u96 96)⟩,⟨⟨Z575,Z6096,Z575,Z575⟩,(R u29 Z1554 29),(R u39 Z2803 39),Z4568⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6604 u104 104) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1836,Z3413,(R Z5110 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5197 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,Z6746,Z959,Z959⟩,Z1946,Z3506⟩,⟨⟨(R Z193 u72 72),(R Z5494 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1255 29),(R Z7121 u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2235,Z3756⟩,⟨⟨Z496,(R (R (R Z5746 u96 96) u112 112) u127 127),Z496,Z496⟩,⟨Z1442,(R (R Z7748 u108 108) u116 116),Z1442,Z1442⟩,(R u113 Z2506 113),(R Z4235 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6252,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u113 (R u65 Z1705 65) 113),Z2999,Z4912⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5266 u96 96) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R Z6842 u116 116),Z997,Z997⟩,(R u39 Z2001 39),Z3574⟩,⟨⟨Z290,(R Z5554 u112 112),Z290,Z290⟩,⟨Z1330,(R Z7270 u104 104),Z1330,Z1330⟩,(R Z2268 u60 60),Z3811⟩,⟨⟨Z536,Z5874,Z536,Z536⟩,⟨(R u29 Z1483 29),(R (R Z7825 u108 108) u118 118),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2575,(R Z4427 u96 96)⟩,⟨⟨(R Z720 u80 80),(R Z6420 u104 104),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1763,(R u45 (R u29 Z3115 29) 45),(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5353,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z6964 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2150,Z3635⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5645 u112 112) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1369,(R Z7523 u104 104),Z1369,Z1369⟩,Z2329,Z3875⟩,⟨⟨Z559,Z6037,Z559,Z559⟩,(R u29 Z1502 29),(R Z2652 u60 60),(R Z4531 u96 96)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z6536,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z1822,Z3325,(R Z5027 u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5426 u112 112),Z141,Z141⟩,⟨Z1161,(R (R Z7018 u108 108) u119 119),Z1161,Z1161⟩,Z2187,Z3708⟩,⟨⟨(R u65 Z434 65),(R (R Z5707 u126 126) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z7610 u104 104),Z1411,Z1411⟩,(R u45 (R u39 Z2384 39) 45),(R Z4104 u112 112)⟩,⟨⟨Z580,Z6136,Z580,Z580⟩,(R u29 Z1564 29),(R u49 Z2907 49),(R Z4603 u112 112)⟩,⟨⟨Z906,(R Z6620 u104 104),Z906,Z906⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3430,(R Z5133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5217 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z6795,Z970,Z970⟩,Z1968,Z3531⟩,⟨⟨(R u65 Z221 65),(R Z5516 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z7148 u104 104) u119 119),Z1304,Z1304⟩,(R Z2239 u108 108),Z3762⟩,⟨⟨Z500,(R Z5800 u126 126),Z500,Z500⟩,⟨(R u124 Z1449 124),(R (R Z7776 u108 108) u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2521 113),(R Z4270 u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6268 u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1733,(R u124 Z3028 124),(R Z4941 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5280 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R Z6861 u104 104),Z1004,Z1004⟩,(R u39 Z2035 39),Z3582⟩,⟨⟨(R Z295 u72 72),(R (R Z5580 u112 112) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,(R Z7324 u104 104),Z1348,Z1348⟩,(R u45 Z2312 45),Z3837⟩,⟨⟨Z542,Z5968,Z542,Z542⟩,(R u93 Z1487 93),(R u49 Z2579 49),(R Z4451 u112 112)⟩,⟨⟨(R u16 Z729 16),(R Z6436 u119 119),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u39 Z1783 39),(R u109 (R u93 Z3151 93) 109),(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5368 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z6986 u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2157,Z3642⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5658 u96 96) u112 112),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1380,(R (R Z7541 u104 104) u118 118),Z1380,Z1380⟩,(R u45 Z2333 45),Z3880⟩,⟨⟨Z567,Z6060,Z567,Z567⟩,(R u29 Z1507 29),(R u49 Z2687 49),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z6552 u118 118),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z1827,Z3339,(R (R Z5050 u112 112) u127 127)⟩⟩,⟨⟨⟨Z165,(R Z5442 u127 127),Z165,Z165⟩,⟨(R Z1172 u24 24),(R Z7029 u118 118),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2196,Z3719⟩,⟨⟨Z459,(R Z5719 u96 96),Z459,Z459⟩,⟨Z1416,(R (R Z7705 u104 104) u108 108),Z1416,Z1416⟩,(R u45 Z2395 45),(R Z4148 u96 96)⟩,⟨⟨(R u16 Z584 16),(R Z6156 u119 119),(R u16 Z584 16),(R u16 Z584 16)⟩,(R u29 Z1568 29),Z2946,(R Z4656 u112 112)⟩,⟨⟨Z924,(R Z6644 u108 108),Z924,Z924⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3455,(R Z5142 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18942 ok18942)
