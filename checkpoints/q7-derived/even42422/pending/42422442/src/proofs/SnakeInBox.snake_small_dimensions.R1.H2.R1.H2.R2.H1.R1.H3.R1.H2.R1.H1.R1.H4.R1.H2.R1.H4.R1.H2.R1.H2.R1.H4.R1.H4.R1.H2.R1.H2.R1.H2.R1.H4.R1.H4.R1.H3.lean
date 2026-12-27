import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s35913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129856946225) (lf 8560117995003019984918) (lf 57349)) (node (lf 103914386137229) (lf 3457357) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 900819985864507408) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 1153018270220419099) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 11208417415) (lf 69826975031351) (lf 8707800041680603316260) (lf 11208417415)) (node (lf 3825606693) (lf 3211639) (lf 3825606693) (lf 3825606693)) (node (lf 141300197695665) (lf 7084369463003828371480) (lf 141300197695665) (lf 141300197695665)) (node (lf 14564384969) (lf 8781397851398063046664) (lf 14564384969) (lf 14564384969))) (node (node (lf 1433743) (lf 141304358953199) (lf 9003083055948826001446) (lf 1433743)) (node (lf 97318524477583) (lf 1143997876691820568) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 9371900838335818137628) (lf 57729259970569) (lf 57729259970569)) (node (lf 942181) (lf 6493929530858903093260) (lf 942181) (lf 942181))) (node (node (lf 47832446984211) (lf 3211543) (lf 9076689904751377694788) (lf 47832446984211)) (node (lf 101716973740197) (lf 1008923975214694486) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 7896071254737473241142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040712) (lf 8560027921910960783380) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 1138823) (lf 141303419363565) (lf 7305658340891777351716) (lf 1138823)) (node (lf 4362313745) (lf 3473751) (lf 4362313745) (lf 4362313745)) (node (lf 1564861) (lf 963880277192015888) (lf 1564861) (lf 1564861)) (node (lf 9003002018649834291348) (lf 5460866824533992112136) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 109960357789828) (lf 140204310421687) (lf 9003074047650059616292) (lf 109960357789828)) (node (lf 15772000427) (lf 3539327) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 8265060162915189489688) (lf 46734412161093) (lf 46734412161093)) (node (lf 761883) (lf 7969822176946659196936) (lf 761883) (lf 761883))) (node (node (lf 44533509398541) (lf 17249067249) (lf 8560172052492199690288) (lf 44533509398541)) (node (lf 3288719405) (lf 1008913529384468508) (lf 3288719405) (lf 3288719405)) (node (lf 128106595147913) (lf 9371810775139363586092) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 6789194529629104635916) (lf 1990891) (lf 1990891))) (node (node (lf 12282159251) (lf 3391789) (lf 9076770970644182138950) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 900803493189845008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130855844003982) (lf 8855337980866691924032) (lf 130855844003982) (lf 130855844003982)) (node (lf 59930564993069) (lf 7231952420594004721684) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 4630618117) (lf 9445818463007429755056) (lf 8781442902787499622436) (lf 4630618117)) (node (lf 1351717) (lf 3490145) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 1144037459110920208) (lf 1581245) (lf 1581245)) (node (lf 119311441649815) (lf 6789068426640514777096) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 24740957921293) (lf 17248985273) (lf 9445525690541763067942) (lf 24740957921293)) (node (lf 130304007577771) (lf 109962102112272) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 6715398554930970476572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241755165) (lf 8781541966586139164680) (lf 6241755165) (lf 6241755165))) (node (node (lf 29139004497941) (lf 3195139) (lf 9076897059339120836656) (lf 29139004497941)) (node (lf 4362477585) (lf 1144013269854871604) (lf 4362477585) (lf 4362477585)) (node (lf 8560262142083443753096) (lf 8265006131814288850990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 7674737324360576057356) (lf 15638241477) (lf 15638241477))) (node (node (lf 48932092846103) (lf 3473719) (lf 9445840980998586548332) (lf 48932092846103)) (node (lf 101717107957927) (lf 1008892084880637968) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716465226405969936) (lf 8265096218100487585864) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 9076689878363098628116) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1543577607) (lf 13724904574675183108148) (lf 7969876235535350530084) (lf 1543577607)) (node (lf 127005875298439) (lf 3211631) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581247) (lf 7895981166252251250712) (lf 1581247) (lf 1581247)) (node (lf 48934106505241) (lf 6125057697579801018376) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 918820095354028164) (lf 17248985325) (lf 9002893904764476096550) (lf 918820095354028164)) (node (lf 8707709976289488437388) (lf 774708756306296856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 8855256896282189807644) (lf 1646665) (lf 1646665)) (node (lf 6510321753) (lf 8707908112678497615880) (lf 6510321753) (lf 6510321753))) (node (node (lf 99516339658901) (lf 3326217) (lf 9445624779629170049080) (lf 99516339658901)) (node (lf 12282405043) (lf 1080969474624847936) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 7822284277342989189172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 8781388847497343172622) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 864786790262095888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 738667307118845964) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 9076536757075279380502) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 155655) (lf 62129856716849) (lf 8560172038198548529174) (lf 155655)) (node (lf 120958896808084) (lf 3211601) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115288703129) (lf 1008906378532012048) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510599237829) (lf 936856480001851419) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 1140924423) (lf 13798700558169410289718) (lf 9445669804630327558180) (lf 1140924423)) (node (lf 7046897701) (lf 3309943) (lf 7046897701) (lf 7046897701)) (node (lf 1153027620231151792) (lf 9371765728147973521432) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123709622493337) (lf 7231916385199915925512) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 44531361898509) (lf 140754603065534) (lf 7231952435987167510576) (lf 44531361898509)) (node (lf 96218744414351) (lf 864776894657355804) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333745161) (lf 9372026939125384740892) (lf 57730333745161) (lf 57730333745161)) (node (lf 942187) (lf 7231862344203410636812) (lf 942187) (lf 942187))) (node (node (lf 84023517546404981246148614) (lf 3391773) (lf 9076734940747651481668) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1080987063388209219) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 7527172402059630149686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 9445471637450629873684) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1204363) (lf 132507192074449) (lf 8707610890496253411364) (lf 1204363)) (node (lf 6509764625) (lf 3211609) (lf 6509764625) (lf 6509764625)) (node (lf 1564843) (lf 954875276826345488) (lf 1564843) (lf 1564843)) (node (lf 65426915254343) (lf 6789032397843495747592) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 1138699) (lf 17249001717) (lf 9076870031144286797860) (lf 1138699)) (node (lf 1417261) (lf 107212584452112) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 8855401009271242670104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614427) (lf 9002839845076273135624) (lf 614427) (lf 614427))) (node (node (lf 82209907429028706310520840) (lf 141304358772929) (lf 9445624775231123537968) (lf 82209907429028706310520840)) (node (lf 4362477615) (lf 1008900880973979692) (lf 4362477615) (lf 4362477615)) (node (lf 128107668906181) (lf 8265105209906579554348) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 8560081960708442816524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14429905047) (lf 3522861) (lf 9445840960107865620550) (lf 14429905047)) (node (lf 65424767508519) (lf 1008889885857349648) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 8855355995265201438784) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 8560117993903508357140) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 10000343173) (lf 16577896691) (lf 7231952429390097743908) (lf 10000343173)) (node (lf 125906229502117) (lf 3228003) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 6641530511643681980440) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 7969660047360073564168) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 80999653353768227677749252) (lf 17248887001) (lf 7969822193439333613606) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 116559171977232) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 8264925057125391384604) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101304989) (lf 7969930263337716285448) (lf 15101304989) (lf 15101304989))) (node (node (lf 46732801122309) (lf 3293443) (lf 7969876246530466807864) (lf 46732801122309)) (node (lf 106114751783085) (lf 1008906383028650038) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 8265042160611307880494) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 9076861010750892507148) (lf 15906676901) (lf 15906676901))) (node (node (lf 31337759285257) (lf 3359035) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 810742494416699408) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 9371954905720602493000) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617368583) (lf 16443662549) (lf 9076680879959936892964) (lf 2617368583)) (node (lf 1035927981061849222) (lf 3342703) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114325175) (lf 7084333434206809341976) (lf 17114325175) (lf 17114325175)) (node (lf 53332287234073) (lf 7674584199774221926408) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 918828892453707908) (lf 140753864851676) (lf 9076689888258703278118) (lf 918828892453707908)) (node (lf 61026184060943) (lf 864774695835664408) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 7896071240443822080028) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657838169) (lf 8781713103371979554824) (lf 8657838169) (lf 8657838169))) (node (node (lf 117110136316053) (lf 3260685) (lf 8707836081472738623544) (lf 117110136316053)) (node (lf 16308953267) (lf 1008916278633300040) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 9371810779537410097204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 9002839848374808018958) (lf 16040927463) (lf 16040927463))) (node (node (lf 119309428007049) (lf 3293509) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 1008901980485435408) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 936825696562053132) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 7305658333195195957270) (lf 17114734831) (lf 17114734831))))) (node (node (node (node (lf 286739) (lf 70926084153425) (lf 9445669796933746163734) (lf 286739)) (node (lf 12751913102) (lf 3375445) (lf 12751913102) (lf 12751913102)) (node (lf 864792845495992472) (lf 918839882200645648) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134705007206597) (lf 936857579513495579) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 40133852274697) (lf 16577880247) (lf 9002983975657512042532) (lf 40133852274697)) (node (lf 7046832137) (lf 3219847) (lf 7046832137) (lf 7046832137)) (node (lf 581699) (lf 7896071238244798824472) (lf 581699) (lf 581699)) (node (lf 15101272265) (lf 8560081958509419560968) (lf 15101272265) (lf 15101272265))) (node (node (lf 3288473615) (lf 70927023743041) (lf 8560118009296671146032) (lf 3288473615)) (node (lf 131404458746023) (lf 900809546141335580) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125765) (lf 8855220876281263800364) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349))) (node (node (lf 100615582834835) (lf 3178785) (lf 9076861041537218084932) (lf 100615582834835)) (node (lf 134702591025301) (lf 1144037463741677664) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027415695) (lf 9371846809433940754486) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 7305658332095684329492) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597587) (lf 141303419347121) (lf 9445480653445977653284) (lf 1597587)) (node (lf 1297089473536000016) (lf 3342681) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 4362575917) (lf 1144026463994478608) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151174) (lf 8707493781512778776584) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 80396297311661228071944203) (lf 17249001705) (lf 7305703377987562766374) (lf 80396297311661228071944203)) (node (lf 59926403915789) (lf 94568939094032) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 6420241642551826022428) (lf 112713432342661) (lf 112713432342661)) (node (lf 1728715) (lf 7674728314962298044424) (lf 1728715) (lf 1728715))) (node (node (lf 12013707411) (lf 17248952545) (lf 8781623053369664536624) (lf 12013707411)) (node (lf 62126769446959) (lf 1008901984982138926) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311039013001) (lf 7084360467899201519662) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 7231952416195958210572) (lf 7047258181) (lf 7047258181))) (node (node (lf 13745439023113) (lf 3375413) (lf 9076843033735778336848) (lf 13745439023113)) (node (lf 34638307581975) (lf 783712100156669968) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395921) (lf 9371900858127027437632) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726061) (lf 9076626827968315326484) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074117765) (lf 16577880243) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 1026915284114751620) (lf 3211625) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592311) (lf 7526974227183351070744) (lf 4362592311) (lf 4362592311)) (node (lf 1108004270018969750) (lf 9076464691784659927048) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 95118293049483) (lf 1153056760913527000) (lf 9002839861568947552294) (lf 95118293049483)) (node (lf 130304007577741) (lf 123151745310736) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 7527082315773431414812) (lf 14430052551) (lf 14430052551)) (node (lf 1810637) (lf 9002947931467330224136) (lf 1810637) (lf 1810637))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 9445615772429915291704) (lf 83418980840614172431630340)) (node (lf 105564995961004) (lf 918839888039215168) (lf 105564995961004) (lf 105564995961004)) (node (lf 1679437) (lf 8265105211006091182126) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 6493992582353198022670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5972893705) (lf 3506491) (lf 5972893705) (lf 5972893705)) (node (lf 135801968418983) (lf 918828887084204048) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 8265105231896812109908) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291503) (lf 6789140491931134230550) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 4765048839) (lf 2007221) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 2617548809) (lf 3482023) (lf 2617548809) (lf 2617548809)) (node (lf 1581121) (lf 6715425574329711493144) (lf 1581121) (lf 1581121)) (node (lf 12691792317210438467608) (lf 6494001586253917896712) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1215980696489771014) (lf 134156258083004) (lf 9445669805729839185958) (lf 1215980696489771014)) (node (lf 91276186993368266130636814) (lf 954852741401444376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745223) (lf 7527172387765978988572) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441489) (lf 9076897037348888281096) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 6641530511650192507012) (lf 3244303) (lf 9076861034940148318264) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 1008918477656555596) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871693) (lf 7822338320538517733428) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 7969669061156398088212) (lf 16577847527) (lf 16577847527))) (node (node (lf 972878684850651272) (lf 3260743) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825655833) (lf 864790088797028368) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 972858889278283796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943791) (lf 9076545764274534137878) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1138821) (lf 111225344864161882050265136) (lf 9076861016248450646038) (lf 1138821)) (node (lf 12751913102) (lf 3490133) (lf 12751913102) (lf 12751913102)) (node (lf 516139) (lf 1080969471201902608) (lf 516139) (lf 516139)) (node (lf 8117540287063797563540) (lf 1153030364848504859) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370119) (lf 16577781975) (lf 8781695104366632828964) (lf 110511187370119)) (node (lf 3154485291) (lf 3408255) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 7822320290746845429784) (lf 1630403) (lf 1630403)) (node (lf 8265118743802991411352) (lf 9445525674049088651272) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 26939175837705) (lf 2105599) (lf 9076626843361478115376) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 963856087936163868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035271) (lf 7379517379178834346028) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 7305658327697637818380) (lf 1925351) (lf 1925351))) (node (node (lf 14429659287) (lf 3309863) (lf 8707800060372300988486) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 783709901133381648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13624729743) (lf 8855446061760190873654) (lf 13624729743) (lf 13624729743)) (node (lf 16040943819) (lf 9076545763175022510100) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1409359877) (lf 9445818464107210014928) (lf 7674638258362913259556) (lf 1409359877)) (node (lf 1351843) (lf 3490139) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 1008923970718318608) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038389123694614) (lf 5534689829625983565832) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11476787339) (lf 16577798329) (lf 8707655927592038826022) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 105564055535632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117111747289221) (lf 7822194192156302082076) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321741) (lf 9076680864566774104072) (lf 6510321741) (lf 6510321741))) (node (node (lf 14161436819) (lf 17248952513) (lf 9076861030542101807152) (lf 14161436819)) (node (lf 7583703085) (lf 963869282075697204) (lf 7583703085) (lf 7583703085)) (node (lf 7969930299079227113608) (lf 7379517380278345973806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 9076626823570268815372) (lf 7852564517) (lf 7852564517))) (node (node (lf 3825410071) (lf 3506485) (lf 9076897081329353392216) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 900805692213133328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 8855446067257749012544) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 9076680871163843870740) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 13221798021) (lf 64329148440629) (lf 9076626836764408348708) (lf 13221798021)) (node (lf 3691372583) (lf 3342697) (lf 3691372583) (lf 3691372583)) (node (lf 8523341879) (lf 8855139800492854706200) (lf 8523341879) (lf 8523341879)) (node (lf 48934106603593) (lf 7305586267904576503816) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112710479093893) (lf 1153056760108089528) (lf 7674728331454972461094) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 139646432993296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430036103) (lf 7379517370382741323804) (lf 14430036103) (lf 14430036103)) (node (lf 8523620447) (lf 8781623031379431981064) (lf 8523620447) (lf 8523620447))) (node (node (lf 117108257235091) (lf 3178761) (lf 8707755016679445807160) (lf 117108257235091)) (node (lf 131954281685166) (lf 963875879145463872) (lf 131954281685166) (lf 131954281685166)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 7674584203072756809742) (lf 7047274567) (lf 7047274567))) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 1080958476085461008) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 9372026976508780085344) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541540398) (lf 7969732112650693017622) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 13355786375) (lf 16443547861) (lf 9076689887159191650340) (lf 13355786375)) (node (lf 7046832167) (lf 3277173) (lf 7046832167) (lf 7046832167)) (node (lf 96718788228421268288241712) (lf 7896017195049270280216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 119311441764505) (lf 7674593206973476683784) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11745222795) (lf 115457138711704186634747966) (lf 9002983976757023670310) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 1008895936929988632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874309) (lf 8855355975473992138780) (lf 57729796874309) (lf 57729796874309)) (node (lf 140752589652176) (lf 6051198665889813790732) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 9076897063737167347768) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 1008922875703066708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 8855446060660679245876) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 7231862348601457147924) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946329101) (lf 3457353) (lf 1946329101) (lf 1946329101)) (node (lf 4362543129) (lf 1008905279020367888) (lf 4362543129) (lf 4362543129)) (node (lf 102762974708232082422267924) (lf 891802890870751259) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372026984762366017710) (lf 7231952421693516349462) (lf 9372026984762366017710) (lf 9372026984762366017710)))))) (node (node (node (node (node (lf 90117) (lf 70926084202601) (lf 9076626829067826954262) (lf 90117)) (node (lf 121506572181645) (lf 3490125) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719513) (lf 918834384642424848) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 1153018270221033520) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 13355901063) (lf 13798732086116386390102) (lf 8781587017975575740452) (lf 13355901063)) (node (lf 3288637449) (lf 3228023) (lf 3288637449) (lf 3288637449)) (node (lf 869299194305118384) (lf 7379517368183718068248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 119311441666201) (lf 9002758780282980319240) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9346855575561) (lf 140754603131118) (lf 9076870032243798425638) (lf 9346855575561)) (node (lf 131403519221927) (lf 1143997876692082712) (lf 131403519221927) (lf 131403519221927)) (node (lf 57730333810761) (lf 8265105201110486532124) (lf 57730333810761) (lf 57730333810761)) (node (lf 827459) (lf 6125057699778824273932) (lf 827459) (lf 827459))) (node (node (lf 47832446984199) (lf 3277079) (lf 9445624786226239815748) (lf 47832446984199)) (node (lf 101716973740181) (lf 1008923970718318659) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145191) (lf 8707601874500905631764) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 1204359) (lf 132507192107217) (lf 7674593222366639472676) (lf 1204359)) (node (lf 6509797393) (lf 3490135) (lf 6509797393) (lf 6509797393)) (node (lf 1548467) (lf 1008916274136809488) (lf 1548467) (lf 1548467)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367))) (node (node (lf 900803497552822404) (lf 140204310323415) (lf 9076861023945032040484) (lf 900803497552822404)) (node (lf 11745452171) (lf 3244417) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 8855355973274968883224) (lf 55531042086981) (lf 55531042086981)) (node (lf 778315) (lf 8560117987306438590472) (lf 778315) (lf 778315))) (node (node (lf 3288473609) (lf 17249067233) (lf 7969885249331675054128) (lf 3288473609)) (node (lf 35737416622125) (lf 1144000075715338268) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311039013061) (lf 7822320301741961707564) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 7231916387398939181068) (lf 1925283) (lf 1925283))) (node (node (lf 14429642899) (lf 3440941) (lf 9076843028238220197958) (lf 14429642899)) (node (lf 1499191) (lf 918817891967762448) (lf 1499191) (lf 1499191)) (node (lf 130855843971214) (lf 7822338327135587500096) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722466349) (lf 7305739396888977145876) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 4630683653) (lf 1990771) (lf 9002803831672416895012) (lf 4630683653)) (node (lf 3557138469) (lf 3514795) (lf 3557138469) (lf 3557138469)) (node (lf 12685058221) (lf 1144046255204073488) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164807) (lf 7231790284410349322248) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 42333143965709) (lf 16443580633) (lf 7231952430489609371686) (lf 42333143965709)) (node (lf 95119232770189) (lf 109955995164688) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 7084333436405832597532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305045) (lf 9002902895471056437256) (lf 15101305045) (lf 15101305045))) (node (node (lf 46731190542357) (lf 3219847) (lf 9445840948013237714992) (lf 46731190542357)) (node (lf 7583834161) (lf 864791194952532022) (lf 7583834161) (lf 7583834161)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 9445669791436188024844) (lf 15638241445) (lf 15638241445))) (node (node (lf 1677893641) (lf 3506487) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957911) (lf 1080949679992307728) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396716473473078722576) (lf 9371900862525073948744) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 130307497500845) (lf 8560226080294565445652) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2617319431) (lf 2007283) (lf 8560172045895129923620) (lf 2617319431)) (node (lf 819750800901554310) (lf 3260783) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114341567) (lf 8264916047727113371672) (lf 17114341567) (lf 17114341567)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 918828891447050372) (lf 17248919741) (lf 7674737338654227218470) (lf 918828891447050372)) (node (lf 1433647) (lf 783709902542848024) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 7379562406379015110684) (lf 44535120453701) (lf 44535120453701)) (node (lf 8657838173) (lf 9003056017858387312648) (lf 8657838173) (lf 8657838173))) (node (node (lf 117108525703317) (lf 3457291) (lf 7969930289725995352120) (lf 117108525703317)) (node (lf 12148170899) (lf 1080969471201927232) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 7896071253637961613364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798663) (lf 9076536752677232869390) (lf 7986798663) (lf 7986798663))) (node (node (lf 101715094446217) (lf 3195205) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 918829986595848208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 738667312957390860) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 6494001593950499291158) (lf 140203907735783) (lf 140203907735783))))) (node (node (node (node (lf 548871) (lf 70926084186217) (lf 8560181045397803286550) (lf 548871)) (node (lf 120958896808076) (lf 3244369) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953526453) (lf 1080963973643681808) (lf 12953526453) (lf 12953526453)) (node (lf 134704738771141) (lf 972885277557686299) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 4899020807) (lf 13798732086115580952630) (lf 8560262117887677497380) (lf 4899020807)) (node (lf 7046733833) (lf 3342711) (lf 7046733833) (lf 7046733833)) (node (lf 1153027620231119024) (lf 7379562404179991855128) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14564368585) (lf 7305703361494888349704) (lf 14564368585) (lf 14564368585))) (node (node (lf 1140973577) (lf 140204243271870) (lf 7305739412282139934768) (lf 1140973577)) (node (lf 131403384971431) (lf 864780749122306076) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135754527527676485877828) (lf 7084333445201925619756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876611) (lf 7305649320498383061004) (lf 876611) (lf 876611))) (node (node (lf 10256777044238889312262) (lf 3440925) (lf 8560262135479863541828) (lf 10256777044238889312262)) (node (lf 103916265447573) (lf 1080987068958376032) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 7822320307239519846454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145161) (lf 6494001592850987663380) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 1335435) (lf 132507192074417) (lf 8781397866791225835556) (lf 1335435)) (node (lf 6510092313) (lf 3227993) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 963882476215304208) (lf 1466539) (lf 1466539)) (node (lf 48934106488855) (lf 7674476113383164837896) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1006739467) (lf 16577896681) (lf 9076897052742051069988) (lf 1006739467)) (node (lf 24741897609229) (lf 89620666875920) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 8855446045267516456984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 104576584825608356753915930) (lf 9076626821371245559816) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1204243) (lf 2105585) (lf 8560226095687728234544) (lf 1204243)) (node (lf 3288719377) (lf 1008913530458210348) (lf 3288719377) (lf 3288719377)) (node (lf 119310502109321) (lf 8855446056262632734764) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069))) (node (node (lf 7896026202252887867526) (lf 3359023) (lf 8560262142076933308496) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 1080947480969019408) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418185) (lf 9371864829330008408128) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 8707691946493453205524) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 11074084997) (lf 16443662547) (lf 7305739405685070168100) (lf 11074084997)) (node (lf 125905692565637) (lf 3260771) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548461) (lf 6715317487938654404632) (lf 1548461) (lf 1548461)) (node (lf 1108004270019068102) (lf 8559955857719852957704) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 81000833945388945089052676) (lf 17248886969) (lf 8560118003799113007142) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 116553870237712) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 8855220867485170778140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 8560172056890246201400) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 1008906378532118582) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980235) (lf 9371846805035894243374) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 6051198666989325418510) (lf 16443547845) (lf 16443547845))) (node (node (lf 48929945329673) (lf 3391803) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 819749693805658128) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206729) (lf 9372026963314640552008) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574827) (lf 9076897043945958047764) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 4764852231) (lf 16443662517) (lf 9445615761434799013924) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 3375473) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 7379481339386699038744) (lf 1564847) (lf 1564847)) (node (lf 12691792317210438565960) (lf 7969732104954111623176) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1171471) (lf 140753864851644) (lf 7969930279830390702118) (lf 1171471)) (node (lf 25841409253391) (lf 900809545872900120) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852103) (lf 8265006121918684200988) (lf 48933703852103) (lf 48933703852103)) (node (lf 8657838161) (lf 9076861008551869251592) (lf 8657838161) (lf 8657838161))) (node (node (lf 99516339626117) (lf 3326221) (lf 8781623057767711047736) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 1144024264971190339) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082885) (lf 7822320306140008218676) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375))) (node (node (lf 972861642219094152) (lf 3162439) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 1080959575597105168) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327403610181) (lf 972854491231772684) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 7674593214670058078230) (lf 140203907735727) (lf 140203907735727))))) (node (node (node (node (lf 548883) (lf 70926084153393) (lf 8781695096670051434518) (lf 548883)) (node (lf 1228942) (lf 3391829) (lf 1228942) (lf 1228942)) (node (lf 499763) (lf 954868679756480528) (lf 499763) (lf 499763)) (node (lf 121510330671253) (lf 972886377069330459) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 4899086345) (lf 17114783975) (lf 9076770951952484466724) (lf 4899086345)) (node (lf 7046897673) (lf 3416479) (lf 7046897673) (lf 7046897673)) (node (lf 614467) (lf 8265006119719660945432) (lf 614467) (lf 614467)) (node (lf 123709622395033) (lf 8781442887394336833544) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 5435957263) (lf 70927023611969) (lf 8707691961886615994416) (lf 5435957263)) (node (lf 131403384938639) (lf 900805692213452828) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 7084360466799689891884) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 9002749775282748817420) (lf 1990885) (lf 1990885))) (node (node (lf 118207768879251) (lf 3244321) (lf 9003083072441500418116) (lf 118207768879251)) (node (lf 103915996881045) (lf 1144046257687216240) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730823) (lf 9371864823832450269238) (lf 16040730823) (lf 16040730823)) (node (lf 16040960235) (lf 7674593213570546450452) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 7158066364012550996100) (lf 132507057660081) (lf 6789194542823244169252) (lf 7158066364012550996100)) (node (lf 10625756967207180632080) (lf 3359067) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362575901) (lf 1008922871206674448) (lf 4362575901) (lf 4362575901)) (node (lf 103366625961301253300994070) (lf 9076428662987640897544) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 9597722763) (lf 17249001689) (lf 7674638259462424887334) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 95668450738192) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 6715389547731715719196) (lf 117111478853765) (lf 117111478853765)) (node (lf 14765670602) (lf 7969876220142187741192) (lf 14765670602) (lf 14765670602))) (node (node (lf 14161191059) (lf 17248952513) (lf 9076770958549554233392) (lf 14161191059)) (node (lf 62125695688721) (lf 1008913530592428078) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 7305739392490930634764) (lf 7852630117) (lf 7852630117))) (node (node (lf 31337759301653) (lf 3391797) (lf 9076861048134287851600) (lf 31337759301653)) (node (lf 65424633159703) (lf 810733698323546128) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418129) (lf 8265105220901695832128) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 7305793440084505690132) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221601413) (lf 16309182643) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 1026919682161262724) (lf 3228009) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592303) (lf 7822122132363240767512) (lf 4362592303) (lf 4362592303)) (node (lf 1108003719927611542) (lf 9445399573259522048008) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112710479093899) (lf 1153056760913526968) (lf 9076626837863919976486) (lf 112710479093899)) (node (lf 103915460010125) (lf 123158389325840) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794375) (lf 8264952078723155656732) (lf 15503794375) (lf 15503794375)) (node (lf 14832738461) (lf 9076734907762302648328) (lf 14832738461) (lf 14832738461))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 7674737348549831868472) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 918839882200670272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388921925) (lf 8855446057362144362542) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 6789140487533087719438) (lf 1892455) (lf 1892455))) (node (node (lf 5973155865) (lf 3522875) (lf 5973155865) (lf 5973155865)) (node (lf 135801968418967) (lf 954857684640038928) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353741) (lf 8855446079352376918102) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541573222) (lf 7231862349700968775702) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 9597689991) (lf 16443547861) (lf 8707755005684329529380) (lf 9597689991)) (node (lf 7046750245) (lf 3391859) (lf 7046750245) (lf 7046750245)) (node (lf 4362543153) (lf 7084360455804573614104) (lf 4362543153) (lf 4362543153)) (node (lf 12691792317210304249880) (lf 6789149491433807593480) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9961448974183116652550) (lf 2089087) (lf 8560262118987189125158) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 954846689523949592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166964745) (lf 8265042150715703230492) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214430691536) (lf 9445840926023005159432) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7822122132367603810436) (lf 3260687) (lf 9445795916415010439224) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 1008918473160097859) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510062301381) (lf 8265060178308352278580) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047))) (node (node (lf 237595) (lf 3293511) (lf 237595) (lf 237595)) (node (lf 4362543157) (lf 918833285130780688) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726248130400632900) (lf 972859988789911574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 6789194535126662774806) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 1204357) (lf 111225898279995991998988336) (lf 6494001601647080685604) (lf 1204357)) (node (lf 1946361873) (lf 3359063) (lf 1946361873) (lf 1946361873)) (node (lf 516123) (lf 1144019866924613648) (lf 516123) (lf 516123)) (node (lf 9003002018649834406036) (lf 972891874627551259) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187370117) (lf 16577781943) (lf 9003056033251550101540) (lf 110511187370117)) (node (lf 3154468875) (lf 3441023) (lf 3154468875) (lf 3154468875)) (node (lf 1663171) (lf 7896107267041817853976) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 7231952413996934955016) (lf 778333) (lf 778333))) (node (node (lf 44531361882121) (lf 17249067249) (lf 7305793455477668479024) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 1008892084880695324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455614601) (lf 7896071249239915102252) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 7969741114352389636108) (lf 1990887) (lf 1990887))) (node (node (lf 100615582834823) (lf 3326247) (lf 9076734941847163109446) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 810731499300257808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040648847) (lf 9371954895824997842998) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 9445480644649884631060) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2483101701) (lf 9445818464107210014896) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 1368227) (lf 3318163) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 1080981565829988368) (lf 12953559221) (lf 12953559221)) (node (lf 119311441748167) (lf 6051198663690790535176) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 909820592747806859) (lf 16577667257) (lf 8781442903887011250214) (lf 909820592747806859)) (node (lf 90673421238059478307602444) (lf 105557613084688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 8264916049926136627228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321693) (lf 7674737322161552801800) (lf 6510321693) (lf 6510321693))) (node (node (lf 945853788350218387) (lf 17248821441) (lf 9003083061446384140336) (lf 945853788350218387)) (node (lf 35737416605713) (lf 1008905283517022260) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560226109437932765320) (lf 8264961095818015064110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 7674728317161321299980) (lf 6778560549) (lf 6778560549))) (node (node (lf 5972893719) (lf 3359031) (lf 9076861061328427384936) (lf 5972893719)) (node (lf 93696104703966975552176150) (lf 918820090991050768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192721) (lf 9371954901322555981888) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 9445615752638705991700) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 7231862348606289805445) (lf 64328208916533) (lf 9445561718239270469668) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 3195245) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 9371648634557661675544) (lf 8523341871) (lf 8523341871)) (node (lf 48934106603545) (lf 7674521149379438624776) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112711552835717) (lf 1153055660596461752) (lf 7969876236634862157862) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 734172511369134104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503777927) (lf 7527091322972686172188) (lf 15503777927) (lf 15503777927)) (node (lf 8523604055) (lf 9002983960264349253640) (lf 8523604055) (lf 8523604055))) (node (node (lf 99516339626131) (lf 3211529) (lf 8781541992974418231352) (lf 99516339626131)) (node (lf 131954281685164) (lf 1008911880586788928) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 7969732108252646506510) (lf 7047274535) (lf 7047274535))) (node (node (lf 119307280507029) (lf 3473729) (lf 119307280507029) (lf 119307280507029)) (node (lf 7010591510958326464662) (lf 1144008871808172048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 882780298318929928) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182190) (lf 8560027923010472411158) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 10134610055) (lf 16443547829) (lf 9445624768634053771300) (lf 10134610055)) (node (lf 3825524745) (lf 3309941) (lf 3825524745) (lf 3825524745)) (node (lf 106115691389105) (lf 8264952076524132401176) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509769) (lf 7969741112153366380552) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11745222791) (lf 115457138711704186634616894) (lf 9076770953051996094502) (lf 11745222791)) (node (lf 97318524510375) (lf 1008889885857701912) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120437257) (lf 7896161312436369653788) (lf 44535120437257) (lf 44535120437257)) (node (lf 140752589619408) (lf 6789068428839538032652) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7822230220957885309060) (lf 3277077) (lf 7674737355146901635140) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 1008922871206674499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 9371954894725486215220) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959))) (node (node (lf 4093878293) (lf 3375437) (lf 4093878293) (lf 4093878293)) (node (lf 11511056563710617616408) (lf 1080962874132037648) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762974726246480931749908) (lf 891802894427799588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 7305739397988488773654) (lf 1974385) (lf 1974385)))))) (node (node (node (node (node (lf 155653) (lf 62129856913489) (lf 7305793441184017317910) (lf 155653)) (node (lf 103364630315148) (lf 3539277) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953526455) (lf 954863182198259728) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 891813885987192859) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 13356032135) (lf 13798732086116386390070) (lf 9002947946860493013028) (lf 13356032135)) (node (lf 7046832165) (lf 3252619) (lf 7046832165) (lf 7046832165)) (node (lf 9445602264933595545776) (lf 8264961083723387158552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14564384921) (lf 9076545756577952743432) (lf 14564384921) (lf 14564384921))) (node (node (lf 1140973581) (lf 1153061708850118846) (lf 9445804913718660546598) (lf 1140973581)) (node (lf 105015240155279) (lf 774708756574732316) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933703852041) (lf 8855446047466539712540) (lf 48933703852041) (lf 48933703852041)) (node (lf 942183) (lf 6493992581253686394892) (lf 942183) (lf 942183))) (node (node (lf 10256632912558071889926) (lf 3326231) (lf 8560226106682844512324) (lf 10256632912558071889926)) (node (lf 99517816152213) (lf 1144031961552699459) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 8855301946572114755638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257865) (lf 9002749779680795328532) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1335431) (lf 132507192107185) (lf 7969741127546529169444) (lf 1335431)) (node (lf 6510092317) (lf 3539287) (lf 6510092317) (lf 6510092317)) (node (lf 1548459) (lf 1080973869248479248) (lf 1548459) (lf 1548459)) (node (lf 48934106587159) (lf 6124949611188743929864) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 109961364447366) (lf 140204310323383) (lf 9445795905419894161444) (lf 109961364447366)) (node (lf 15772016811) (lf 89620398407696) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 8265096191712208519192) (lf 46734412128261) (lf 46734412128261)) (node (lf 778267) (lf 8707691939896383438856) (lf 778267) (lf 778267))) (node (node (lf 5435957257) (lf 17249067201) (lf 8560181059691454447664) (lf 5435957257)) (node (lf 26941189365777) (lf 864785697394393132) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107132035269) (lf 7822338316140471222316) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 7305703363693911605260) (lf 1990851) (lf 1990851))) (node (node (lf 12282159239) (lf 3457325) (lf 9076861042636729712710) (lf 12282159239)) (node (lf 31339772796967) (lf 954846689523597328) (lf 31339772796967) (lf 31339772796967)) (node (lf 130855441318030) (lf 7896125303430559924288) (lf 130855441318030) (lf 130855441318030)) (node (lf 13429734148749317144652) (lf 7674674278363839266836) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 4630814725) (lf 7986913395) (lf 9076590807967389319204) (lf 4630814725)) (node (lf 6778429477) (lf 3162467) (lf 6778429477) (lf 6778429477)) (node (lf 12685058205) (lf 6346382606463792283672) (lf 12685058205) (lf 12685058205)) (node (lf 118211661586583) (lf 7305577260705321746440) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 42334217707533) (lf 16443580601) (lf 7305739406784581795878) (lf 42334217707533)) (node (lf 130303739125901) (lf 112161125400592) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 7527055294175667142684) (lf 1630279) (lf 1630279)) (node (lf 15101305037) (lf 9076689871766028861448) (lf 15101305037) (lf 15101305037))) (node (node (lf 46732801155093) (lf 3260675) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 7583703057) (lf 864791188510081078) (lf 7583703057) (lf 7583703057)) (node (lf 5167996939) (lf 7822320302841473335342) (lf 5167996939) (lf 5167996939)) (node (lf 16443613413) (lf 9002983962463372509196) (lf 16443613413) (lf 16443613413))) (node (node (lf 3825410069) (lf 3522871) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 1144000075715018768) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 8265105225299742343240) (lf 14027432137) (lf 14027432137)) (node (lf 15906480301) (lf 9076770943156391444500) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4764803079) (lf 16443662549) (lf 8707745998485074772004) (lf 4764803079)) (node (lf 1035927981531652258) (lf 3285391) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819292335) (lf 8855211858086892765208) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332377) (lf 6789140484234552836104) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 918828892453707914) (lf 16443613405) (lf 7969885243834116915238) (lf 918828892453707914)) (node (lf 26941189316623) (lf 810737553325326360) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 7527136358968959959068) (lf 48933166964805) (lf 48933166964805)) (node (lf 70925010280529) (lf 9076842994153359736840) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 99516071190661) (lf 3178765) (lf 8560226100085774745656) (lf 99516071190661)) (node (lf 16308936883) (lf 1144019869408149568) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798631) (lf 9445471634152094990350) (lf 7986798631) (lf 7986798631))) (node (node (lf 119307280490633) (lf 3227973) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 954858784151683088) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 882782497342185484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 6789149499130388987926) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 155659) (lf 62129722695761) (lf 8560226081394077073430) (lf 155659)) (node (lf 990895282651824268) (lf 3260753) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12416622745) (lf 1144014369366392848) (lf 12416622745) (lf 12416622745)) (node (lf 119311307415701) (lf 1107993268392067099) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1140924421) (lf 17114783987) (lf 8707836070477622345764) (lf 1140924421)) (node (lf 3825606665) (lf 3449251) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620096901296) (lf 7527136356769936703512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 119311307448473) (lf 7674638242969750470664) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 26939175854089) (lf 2105473) (lf 7674674293757002055728) (lf 26939175854089)) (node (lf 131403384971407) (lf 864776894858919964) (lf 131403384971407) (lf 131403384971407)) (node (lf 99135164195684672269221896) (lf 7895990184446622285868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106994141370981130044981282) (lf 7674584201973245181964) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10256777044238822162438) (lf 3473693) (lf 9076770969544670511172) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 1144037461594194016) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415751) (lf 8265042165009354391606) (lf 14027415751) (lf 14027415751)) (node (lf 1080992019110461640) (lf 6789149498030877360148) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 1597579) (lf 132507057856721) (lf 9002758795676143108132) (lf 1597579)) (node (lf 6510092305) (lf 3277145) (lf 6510092305) (lf 6510092305)) (node (lf 104466222563498) (lf 1008918473160097808) (lf 104466222563498) (lf 104466222563498)) (node (lf 65426915254295) (lf 7969624018563054534664) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 2885804043) (lf 16577896665) (lf 6789194543922755797030) (lf 2885804043)) (node (lf 59926403964941) (lf 85766403489808) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747322053) (lf 9371954879332323426328) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810643) (lf 9445561702846107680776) (lf 1810643) (lf 1810643))) (node (node (lf 1543675923) (lf 2105569) (lf 9445669811227397324848) (lf 1543675923)) (node (lf 7583703087) (lf 864786796906020910) (lf 7583703087) (lf 7583703087)) (node (lf 128106595131529) (lf 9371954890327439704108) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 9076590794773249785868) (lf 7315726437) (lf 7315726437))) (node (node (lf 1253401) (lf 3408175) (lf 8707836094666878156880) (lf 1253401)) (node (lf 30239992635415) (lf 1143997876691730448) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535388905489) (lf 7896161332227578953792) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 8781478922788425629716) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13221568645) (lf 16443662515) (lf 7674674287159932289060) (lf 13221568645)) (node (lf 810742502000967812) (lf 3309923) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548445) (lf 7084252369413516525592) (lf 1548445) (lf 1548445)) (node (lf 972895731106496662) (lf 8781316786604770230280) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 81000834017446539126980612) (lf 17248755897) (lf 8707691956389057855526) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 117653516083216) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 9371729701549977747484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1810645) (lf 8707800026287440527368) (lf 1810645) (lf 1810645))) (node (node (lf 83418980732527781374738436) (lf 3326211) (lf 9002893914660080746552) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 900825489529700416) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925323) (lf 8265060175009817395246) (lf 1925323) (lf 1925323)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813))) (node (node (lf 48932092846101) (lf 3440955) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 864785690750451728) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948553) (lf 8265105227498765598796) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 6125057705276382412822) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 2617434119) (lf 2007269) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 3288653861) (lf 3408241) (lf 3288653861) (lf 3288653861)) (node (lf 17114325167) (lf 8264925054926368129048) (lf 17114325167) (lf 17114325167)) (node (lf 12691792317210438565912) (lf 8560027915313891016712) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 25839664226315) (lf 140753864720572) (lf 8560226090190170095654) (lf 25839664226315)) (node (lf 61026049810471) (lf 900803493190197272) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874311) (lf 8855301932278463594524) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194929471084095537232) (lf 9445795890026731372552) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117108525670533) (lf 3162383) (lf 9002983986652628320312) (lf 117108525670533)) (node (lf 1482805) (lf 954875276826345539) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 6789077440436839301140) (lf 15638257863) (lf 15638257863))) (node (node (lf 972878684850667668) (lf 3211591) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543159) (lf 1144009971319816208) (lf 4362543159) (lf 4362543159)) (node (lf 48933972254741) (lf 1152998479010947084) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 7969741119849947774998) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129454063665) (lf 9076843001849941131286) (lf 77978150488493595035746308)) (node (lf 1556630) (lf 3424597) (lf 1556630) (lf 1556630)) (node (lf 499755) (lf 963875879145439248) (lf 499755) (lf 499755)) (node (lf 134704470204565) (lf 1044943972181000219) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 4899151881) (lf 17114783959) (lf 9445705833427346587684) (lf 4899151881)) (node (lf 10920724719606016802824) (lf 3359103) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 680003) (lf 8855301930079440338968) (lf 680003) (lf 680003)) (node (lf 15101272217) (lf 9002803816279254106120) (lf 15101272217) (lf 15101272217))) (node (node (lf 44533509398543) (lf 70926084087873) (lf 8781478938181588418608) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 918820090991370268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 7379508371979579588652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 9445471633052583362572) (lf 1876163) (lf 1876163))) (node (node (lf 10268893319) (lf 3277089) (lf 7969930297422576746566) (lf 10268893319)) (node (lf 134702322458773) (lf 702645106632753168) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027382927) (lf 9371900852629469298742) (lf 14027382927) (lf 14027382927)) (node (lf 15906726091) (lf 7969741118750436147220) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1089541) (lf 141303419314353) (lf 7231916400593078714404) (lf 1089541)) (node (lf 303139) (lf 3391835) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1080980466318344208) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151126) (lf 6051171642093026263048) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 11476770955) (lf 17249001657) (lf 7969786164642314584102) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 98966985670672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125907571875973) (lf 7084324429206577840156) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525))) (node (node (lf 12013723795) (lf 17248821441) (lf 9445705840024416354352) (lf 12013723795)) (node (lf 4362477613) (lf 819754099167117364) (lf 4362477613) (lf 4362477613)) (node (lf 128107668906121) (lf 8264952088618760306734) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 7674674273965792755724) (lf 7315693637) (lf 7315693637))) (node (node (lf 48929945346069) (lf 3424565) (lf 9076843038133824847960) (lf 48929945346069)) (node (lf 93694038668630720082395158) (lf 819740897712504848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 8855401031261475225664) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 7674728321559367811092) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 11074183301) (lf 1108019665060905138) (lf 8781478931584518651940) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 3260777) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 7895909108658213191704) (lf 8523358271) (lf 8523358271)) (node (lf 1777753) (lf 6789077433839769534472) (lf 1777753) (lf 1777753))) (node (node (lf 112711552835723) (lf 1153056760913395896) (lf 9445561719338782097446) (lf 112711552835723)) (node (lf 130303739076749) (lf 131952334995472) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512007) (lf 8855247889082935050268) (lf 13490512007) (lf 13490512007)) (node (lf 1810589) (lf 9445669789237164769288) (lf 1810589) (lf 1810589))) (node (node (lf 86321931657363) (lf 3514795) (lf 7969885253729721565240) (lf 86321931657363)) (node (lf 131953275027628) (lf 954868685058244672) (lf 131953275027628) (lf 131953275027628)) (node (lf 42336231399437) (lf 9371954891426951331886) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167))) (node (node (lf 48932092846089) (lf 3350935) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015642742935) (lf 963864884028997648) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567834670) (lf 7305649325995941199894) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 10134560903) (lf 16443547829) (lf 8781541981979301953572) (lf 10134560903)) (node (lf 3825606695) (lf 3178869) (lf 3825606695) (lf 3825606695)) (node (lf 70922862534705) (lf 7379508360984463310872) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709622509781) (lf 7231871349203642138632) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1215997189231337478) (lf 70927023792239) (lf 8707836071577133973542) (lf 1215997189231337478)) (node (lf 91277957880799342247591950) (lf 963853888912908312) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 7822338307344378200092) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709823844560) (lf 6051171644292049518604) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7822230220957885309074) (lf 3326223) (lf 9003083065844430651448) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 1008918479804039244) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 8265096207105371308084) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 6493992585651732906004) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 35737953542169) (lf 954862082686615568) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762089264516544363790356) (lf 1153003976569085974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911023) (lf 7969786155846221561878) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 1335429) (lf 111225898279995991730552880) (lf 6789149506826970382372) (lf 1335429)) (node (lf 4362313753) (lf 3408215) (lf 4362313753) (lf 4362313753)) (node (lf 417835) (lf 918844280247222288) (lf 417835) (lf 417835)) (node (lf 9002984002601856041108) (lf 1044953867785797659) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 83572078723204) (lf 16577650871) (lf 9076843009546522525732) (lf 83572078723204)) (node (lf 11745468587) (lf 3473791) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 8265042148516679974936) (lf 1728707) (lf 1728707)) (node (lf 761939) (lf 7305739390291907379208) (lf 761939) (lf 761939))) (node (node (lf 3288473613) (lf 17249067233) (lf 7674728336952530599984) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1008895937198424092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906183) (lf 8265006130714777223212) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 9076545758776975998988) (lf 1892547) (lf 1892547))) (node (node (lf 118207768879239) (lf 3424553) (lf 9445669823322025230406) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 819738698689216528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855844004038) (lf 7822320312737077985344) (lf 130855844004038) (lf 130855844004038)) (node (lf 1071986469458493610) (lf 6789194534027151147028) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 4630585349) (lf 8892402629997261095088) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 1400995) (lf 3375457) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 1144031961552699408) (lf 12953559213) (lf 12953559213)) (node (lf 119311441748119) (lf 6124985639985762959368) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1155085) (lf 17248985321) (lf 9002803832771928522790) (lf 1155085)) (node (lf 97318390292645) (lf 107215269134352) (lf 97318390292645) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 8855211860285916020764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820749) (lf 7969885227341442498568) (lf 6241820749) (lf 6241820749))) (node (node (lf 1220629) (lf 3162371) (lf 9076870037741356564528) (lf 1220629)) (node (lf 62126769446957) (lf 1008905279020490804) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262138234951729288) (lf 7379562416274619760686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 7969876222341210996748) (lf 15906709733) (lf 15906709733))) (node (node (lf 31337759301641) (lf 3408183) (lf 9076870070726705397868) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 954848888546885648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716473473078755400) (lf 9372026958916594040896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177901) (lf 7674737328758622568468) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1105927) (lf 1675403390463279188) (lf 7305793448880598712356) (lf 1105927)) (node (lf 100617059360903) (lf 3244397) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 7084324427007554584600) (lf 12953575607) (lf 12953575607)) (node (lf 53332287348809) (lf 8559964864919107715080) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 112711552966797) (lf 1040507) (lf 8560172046994641551398) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 702645109250031640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023044231) (lf 7822239228152575868956) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843297) (lf 9076770936559321677832) (lf 1843297) (lf 1843297))) (node (node (lf 117108525670547) (lf 3227913) (lf 9002902921859335503928) (lf 117108525670547)) (node (lf 1466419) (lf 1008911876090257472) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986864231) (lf 8560027918612425900046) (lf 7986864231) (lf 7986864231))) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 810743593928343568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 891787497707888648) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 8707601875600417259542) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 11208351879) (lf 16443416757) (lf 7969930278730879074340) (lf 11208351879)) (node (lf 7046897703) (lf 3342709) (lf 7046897703) (lf 7046897703)) (node (lf 106115557171377) (lf 8855247886883911794712) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272279) (lf 8560036922513145774088) (lf 15101272279) (lf 15101272279))) (node (node (lf 1171591) (lf 115457138711704186097745982) (lf 9076861025044543668262) (lf 1171591)) (node (lf 97318524510351) (lf 1008913529116033048) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745221) (lf 8265096193911231774748) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 8559955859918876213260) (lf 843877) (lf 843877))) (node (node (lf 1237015) (lf 3326229) (lf 7969885260326791331908) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 1008922877850550356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121509793800333) (lf 7379562420672666271798) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 6241361941) (lf 3391821) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 1144013269854748688) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400518164) (lf 936838887815544859) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946281) (lf 7674674279463350894614) (lf 62129856946281) (lf 62129856946281)))))) (node (node (node (node (node (lf 548869) (lf 62129856913457) (lf 7674728322658879438870) (lf 548869)) (node (lf 120956816359564) (lf 3178833) (lf 120956816359564) (lf 120956816359564)) (node (lf 12416639129) (lf 963870381587218448) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 891820483057057819) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 1122313) (lf 13798732086116386258998) (lf 9076734923155465437220) (lf 1122313)) (node (lf 3825508361) (lf 3277175) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620231151800) (lf 8855256894083166552088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101272277) (lf 6789194527430081380360) (lf 15101272277) (lf 15101272277))) (node (node (lf 26939175854093) (lf 140754603131070) (lf 9076897053841562697766) (lf 26939175854093)) (node (lf 131403519221903) (lf 810737553593761820) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 9371954881531346681884) (lf 57729796874249) (lf 57729796874249)) (node (lf 843843) (lf 6789140486433576091660) (lf 843843) (lf 843843))) (node (node (lf 10256777027746147745798) (lf 3375389) (lf 8781587035567761784900) (lf 10256777027746147745798)) (node (lf 134702322573461) (lf 1080987066810892384) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 9371810780636921724982) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 9076536755975767752724) (lf 16175145189) (lf 16175145189)))) (node (node (node (lf 1597575) (lf 141303419363561) (lf 8560036937906308562980) (lf 1597575)) (node (lf 4362280977) (lf 3178841) (lf 4362280977) (lf 4362280977)) (node (lf 1564851) (lf 1144024264971190288) (lf 1564851) (lf 1564851)) (node (lf 52232775720983) (lf 6493884492663606050824) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 109961364447364) (lf 9372058511608756486326) (lf 9003083054849314373668) (lf 109961364447364)) (node (lf 8633859947400709554314) (lf 83567380201488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 8265105198911463276568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 680011) (lf 8781478916191355863048) (lf 680011) (lf 680011))) (node (node (lf 5436219409) (lf 141304358904001) (lf 8781541988576371720240) (lf 5436219409)) (node (lf 62125695688749) (lf 1008900885470511148) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 7674638245168773726220) (lf 1990819) (lf 1990819))) (node (node (lf 14429642887) (lf 3506477) (lf 9445804931310846591046) (lf 14429642887)) (node (lf 31339772698647) (lf 963853888912556048) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 8265060184905422045248) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 7969822183543728963604) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 9463472261) (lf 111830139851395719213236274) (lf 9445525689442251440164) (lf 9463472261)) (node (lf 99517413499013) (lf 3195235) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548469) (lf 6420169582758764707864) (lf 1548469) (lf 1548469)) (node (lf 135804116164759) (lf 7674512142180183867400) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 42334217805837) (lf 16443449529) (lf 7674674288259443916838) (lf 42334217805837)) (node (lf 103915728511141) (lf 112155286855696) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736550504451858498) (lf 7822203199355556839452) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843421) (lf 9445624753240890982408) (lf 1843421) (lf 1843421))) (node (node (lf 46732801187861) (lf 3285391) (lf 7674728341350577111096) (lf 46732801187861)) (node (lf 62126769446929) (lf 900819985864613942) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679563) (lf 7896107279136445759534) (lf 1679563) (lf 1679563)) (node (lf 15906676933) (lf 9445705820233207054348) (lf 15906676933) (lf 15906676933))) (node (node (lf 5972893717) (lf 3211577) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091735) (lf 783720896249823248) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206733) (lf 8855401035659521736776) (lf 15101206733) (lf 15101206733)) (node (lf 8855504637150434525356) (lf 9076843000750429503508) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1543626759) (lf 16443662517) (lf 9002893903664964468772) (lf 1543626759)) (node (lf 1035923583015338118) (lf 3309935) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1564855) (lf 9371720692151699734552) (lf 1564855) (lf 1564855)) (node (lf 48933972287513) (lf 7305649318299359805448) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7527046286980775231620) (lf 16443613373) (lf 9002902911963730853926) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 819738699561877528) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 7822284264148849655836) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510288977) (lf 9445777875628221857800) (lf 6510288977) (lf 6510288977))) (node (node (lf 117108257235077) (lf 3195149) (lf 9076734934150581715000) (lf 117108257235077)) (node (lf 12282388627) (lf 1144019866924638272) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 8855301945472603127860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6912794663) (lf 6789149494732342476814) (lf 6912794663) (lf 6912794663))) (node (node (lf 119309428007061) (lf 3260741) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 963865983540641808) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 891789696731144204) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 7231871356900223533078) (lf 132507192058031) (lf 132507192058031))))) (node (node (node (node (lf 548875) (lf 62129722499121) (lf 8707800033984021921814) (lf 548875)) (node (lf 12819030159) (lf 3342673) (lf 12819030159) (lf 12819030159)) (node (lf 12953526425) (lf 900825483422728208) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771093) (lf 1153029265336860699) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1677860873) (lf 16577880279) (lf 8781623046772594769956) (lf 1677860873)) (node (lf 7046897713) (lf 3187075) (lf 7046897713) (lf 7046897713)) (node (lf 565315) (lf 7822284261949826400280) (lf 565315) (lf 565315)) (node (lf 14564368537) (lf 7969786148149640167432) (lf 14564368537) (lf 14564368537))) (node (node (lf 44531361898505) (lf 70927023743073) (lf 7969822198936891752496) (lf 44531361898505)) (node (lf 105015105872015) (lf 878307490923020316) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455614661) (lf 8264925065921484406828) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 7969732107153134878732) (lf 1892581) (lf 1892581))) (node (node (lf 10268893331) (lf 3490077) (lf 9076843027138708570180) (lf 10268893331)) (node (lf 134702591025317) (lf 1144037459110920259) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730827) (lf 8855337975369133785142) (lf 16040730827) (lf 16040730827)) (node (lf 1925227) (lf 7231871355800711905300) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1335443) (lf 132507057856689) (lf 9076545771971115532324) (lf 1335443)) (node (lf 1297089471120080912) (lf 3293529) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 4362575925) (lf 1080976068271767568) (lf 4362575925) (lf 4362575925)) (node (lf 65426780905495) (lf 8559919828922833928200) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 5033287691) (lf 16577896633) (lf 7231916401692590342182) (lf 5033287691)) (node (lf 26941055082509) (lf 107212852920336) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 9372026936926361485336) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635))) (node (node (lf 10134659219) (lf 2105537) (lf 8560262124484747264048) (lf 10134659219)) (node (lf 35737416622097) (lf 900815587818102830) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668971721) (lf 9372026947921477763116) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 9445525676248111906828) (lf 7852597349) (lf 7852597349))) (node (node (lf 1677910037) (lf 3457327) (lf 9445705857616602398800) (lf 1677910037)) (node (lf 65424633258023) (lf 774704900767711248) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 9002839851673342902292) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10000375941) (lf 16577880275) (lf 7969822192339821985828) (lf 10000375941)) (node (lf 1026919682631049378) (lf 3178857) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 7379400274593406222360) (lf 1564735) (lf 1564735)) (node (lf 1108004270019068054) (lf 9002677715489687502856) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 81000834017453136398098436) (lf 15638143161) (lf 8781478932684030279718) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 123156241842192) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504384708614) (lf 7084360458003596869660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14832803997) (lf 8781587002582412951560) (lf 14832803997) (lf 14832803997))) (node (node (lf 83418980840616371656237074) (lf 3350935) (lf 9076680890955053170744) (lf 83418980840616371656237074)) (node (lf 132504104607917) (lf 900825483422752832) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663115) (lf 8265096203806836424750) (lf 1663115) (lf 1663115)) (node (lf 15369543845) (lf 6125057700878335901710) (lf 15369543845) (lf 15369543845))) (node (node (lf 3825410057) (lf 3473723) (lf 3825410057) (lf 3825410057)) (node (lf 100617327796375) (lf 900814488306286608) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175079633) (lf 8855446073854818779212) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324271) (lf 6493992586751244533782) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 4764917767) (lf 2007253) (lf 7969885242734605287460) (lf 4764917767)) (node (lf 3825524773) (lf 3457393) (lf 3825524773) (lf 3825524773)) (node (lf 2089151) (lf 8855220865286147522584) (lf 2089151) (lf 2089151)) (node (lf 12691760790363645214744) (lf 9076536749378697986056) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9961448974183116652550) (lf 140753327849660) (lf 9076734924254977064998) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 918817891968114712) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453641) (lf 9371810766343270563868) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890961617) (lf 9445804897225986129928) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117110136348821) (lf 3211535) (lf 9076770962947600744504) (lf 117110136348821)) (node (lf 31339638579237) (lf 963882476215304259) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 7674521155976508391444) (lf 15638257831) (lf 15638257831))) (node (node (lf 972878684850667656) (lf 3227975) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558553) (lf 819754091852234768) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 738671705165357076) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718443) (lf 8560036930209727168534) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1106053) (lf 70926083956785) (lf 9445777883324803252246) (lf 1106053)) (node (lf 1556622) (lf 3473749) (lf 1556622) (lf 1556622)) (node (lf 516147) (lf 1008911876090232848) (lf 516147) (lf 516147)) (node (lf 9003002018649834406084) (lf 1062958370958917659) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79791760533807327459983364) (lf 17114783927) (lf 8707908128071660404772) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 9371810764144247308312) (lf 1614019) (lf 1614019)) (node (lf 14564270233) (lf 9076590792574226530312) (lf 14564270233) (lf 14564270233))) (node (node (lf 1140957193) (lf 14167680482237615964224) (lf 9002839867066505691184) (lf 1140957193)) (node (lf 8781442908838841073806) (lf 954848888547205148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013063) (lf 8264952087519248678956) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876131) (lf 6494001588452941152268) (lf 1876131) (lf 1876131))) (node (node (lf 12282175639) (lf 3260711) (lf 8560226107782356140102) (lf 12282175639)) (node (lf 6936804533563976614036) (lf 774702701744422928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730767) (lf 8265105215404137693238) (lf 16040730767) (lf 16040730767)) (node (lf 15906726059) (lf 9002758786880050085908) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 872488965) (lf 132506789224625) (lf 7305703376888051138596) (lf 872488965)) (node (lf 319523) (lf 3473755) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 1144030862041055248) (lf 4094074909) (lf 4094074909)) (node (lf 103367511405016791359471638) (lf 8707502788712033533960) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 13624254603) (lf 16577798361) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 100066497314832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 7527046286976412385308) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321749) (lf 9002893888271801679880) (lf 6510321749) (lf 6510321749))) (node (node (lf 14161207443) (lf 17248952545) (lf 8781695110963702595632) (lf 14161207443)) (node (lf 3288702993) (lf 864790095440904244) (lf 3288702993) (lf 3288702993)) (node (lf 8560262142083443769540) (lf 7084369475098456277038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 9002839847275296391180) (lf 7852564549) (lf 7852564549))) (node (node (lf 1677910025) (lf 3473717) (lf 9076861052532334362712) (lf 1677910025)) (node (lf 93696104730989123407855654) (lf 864776894657298448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 9371909865326282195008) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 8560172037099036901396) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 13221666949) (lf 2007157) (lf 9002839860469435924516) (lf 13221666949)) (node (lf 1368103) (lf 3309929) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 8264843990133075312664) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 95118293049477) (lf 1108019664322756792) (lf 7305793449980110340134) (lf 95118293049477)) (node (lf 130304812884109) (lf 139648916504592) (lf 130304812884109) (lf 130304812884109)) (node (lf 15503909063) (lf 7084369465202851627036) (lf 15503909063) (lf 15503909063)) (node (lf 6510338135) (lf 8560262102494514708488) (lf 6510338135) (lf 6510338135))) (node (node (lf 99516071190675) (lf 3547567) (lf 8560181064089500958776) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 954868679756505152) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986815079) (lf 7305649321597894688782) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122774184073) (lf 3375425) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 1008900880973791248) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069898653896) (lf 9372026971011221946454) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503521126143666995246) (lf 7674584207470803320854) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 11208302727) (lf 16443416757) (lf 9002902910864219226148) (lf 11208302727)) (node (lf 3288653833) (lf 3195253) (lf 3288653833) (lf 3288653833)) (node (lf 8657575993) (lf 7822230218754297856024) (lf 8657575993) (lf 8657575993)) (node (lf 14564384981) (lf 7305658325498614562824) (lf 14564384981) (lf 14564384981))) (node (node (lf 1171595) (lf 115457138711704186634747998) (lf 8781623047872106397734) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 963877532842246168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933703852101) (lf 8265060165114212745244) (lf 48933703852101) (lf 48933703852101)) (node (lf 140752589652184) (lf 8707502790911056789516) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7822230218758660702340) (lf 3490065) (lf 9076870042139403075640) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 1144026463994478659) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 8265105214304626065460) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 6789140490831622602772) (lf 16577781959) (lf 16577781959))) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 963869282075574288) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 792723697592205339) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 9076590800270807924758) (lf 17114718383) (lf 17114718383))))) (node (node (node (node (lf 1597573) (lf 132507192107241) (lf 7231871364596804927524) (lf 1597573)) (node (lf 6509797401) (lf 3424599) (lf 6509797401) (lf 6509797401)) (node (lf 94905178124558540946620442) (lf 954873077803057168) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003002017000365523092) (lf 1062968266563715099) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 900803497552822404) (lf 140204310421719) (lf 9445777891021384646692) (lf 900803497552822404)) (node (lf 11611234443) (lf 3506559) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 9371846792941266337816) (lf 1613893) (lf 1613893)) (node (lf 761931) (lf 7674674271766769500168) (lf 761931) (lf 761931))) (node (node (lf 5435957261) (lf 17249067201) (lf 7969876242132420296752) (lf 5435957261)) (node (lf 1450033) (lf 1008892084880957468) (lf 1450033) (lf 1450033)) (node (lf 119310502125705) (lf 8855301941074556616748) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 9445480640251838119948) (lf 1892515) (lf 1892515))) (node (node (lf 118209782161559) (lf 3375405) (lf 8560262136579375169606) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 864774695634010128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114362766901390) (lf 8265042170506912530496) (lf 114362766901390) (lf 114362766901390)) (node (lf 1941613) (lf 9076590799171296296980) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409392645) (lf 9445818464106941382832) (lf 8707655926492527198244) (lf 1409392645)) (node (lf 1466531) (lf 3440993) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 1080987063388209168) (lf 12953559197) (lf 12953559197)) (node (lf 135804250415303) (lf 6493920521460625080328) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 42332338626571) (lf 17248985305) (lf 9076590809066900946982) (lf 42332338626571)) (node (lf 97318390292621) (lf 109955994902544) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 6641611578635998052380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701))) (node (node (lf 46732801122323) (lf 3187075) (lf 9445804919216218685488) (lf 46732801122323)) (node (lf 62125695672337) (lf 1008913530995081268) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262142083443769480) (lf 7896071250339426730030) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 9445615748240659480588) (lf 16443580645) (lf 16443580645))) (node (node (lf 48929945346057) (lf 3424567) (lf 9076897092324469669996) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 963856087935844368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396644407632368042000) (lf 8855355999663247949896) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906676941) (lf 8560181044298291658772) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1006706695) (lf 1675403390463279156) (lf 7674728330355460833316) (lf 1006706695)) (node (lf 127005875364007) (lf 3162479) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 7527046284777389129752) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348761) (lf 9076473698983914684424) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 774704907278172292) (lf 1007731) (lf 8781532975879558823974) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 878287699444989976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 8264961085922410414108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338137) (lf 9445705818034183798792) (lf 6510338137) (lf 6510338137))) (node (node (lf 86321931657349) (lf 3260681) (lf 9076689898154307928120) (lf 86321931657349)) (node (lf 3691421747) (lf 1008913531800387648) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 8707601871202370748430) (lf 7449927751) (lf 7449927751))) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 819750793317302288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 972852292208517128) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 9002749780780306956310) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13355835527) (lf 2023543) (lf 8560226089090658467876) (lf 13355835527)) (node (lf 7046750217) (lf 3162487) (lf 7046750217) (lf 7046750217)) (node (lf 141300197728433) (lf 9371756720948718764056) (lf 141300197728433) (lf 141300197728433)) (node (lf 123709622509721) (lf 8707610875103090622472) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11745222791) (lf 115457101795695841518534718) (lf 9445795906519405789222) (lf 11745222791)) (node (lf 105015240155303) (lf 1080947480969371672) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933166948361) (lf 8855392004271011168284) (lf 48933166948361) (lf 48933166948361)) (node (lf 876645) (lf 6051207673089068548108) (lf 876645) (lf 876645))) (node (node (lf 47832447000599) (lf 3162391) (lf 8560181070686570725444) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 1144030862041055299) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161865) (lf 7969732111551181389844) (lf 7584161865) (lf 7584161865))) (node (node (lf 85837127663780156267462668) (lf 3440973) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 864791188308672528) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307530437) (lf 936838890701586468) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084202605) (lf 7969822184643240591382) (lf 70926084202605) (lf 70926084202605)))))))
set_option maxRecDepth 524288 in
private def p35913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f413f9022857f0b3415f842ca68f48344f65345802e008c307839102ed4d0682f807920da139c03b902300ea3f5c871805d04fa41349a19341014d4d0e0d681e903c641f47be862b025a061a9a0c05d2102417c03c906d00ee438c03a8fd7204609f482684e7091e1df429b88bb119a421c844931110164cfe4f99335a66a1e0249fc93f13c14cf639087f8a6770b4407185510afe417c01e84a8a673005c010872d26714cde1689336a673420439882d120be4cde2bf80e28c7b18f435953359476295a999d287149d4cc61e69086a65f123c39b932d8bd612aa995c5eb21094a4e24c851525254ca604293278a2a4c82992c6792647176c3275321809a028298fc00d01e14c762f684aaa62f4c4498b8188a6371d2c3059294a3af125c8eb531994ee217a0c3c491099a061c98bd30513e14c560df93138c56326a988c7630c5e1332987c1df25090f8e3bb807909bd0f861f0842707c54c3602392d2a617019c0c35309950a25c2392c7250e364c1e32084dea60b29944c143a18a6a029a1cec3a108460e72981c6c30de9482e042920aa603066432752ff8b9e1be297ec70d1106291c5488a80a5f71fa4481521b88da486a97cc469120d4bde023809d0042038a97ac23900a20932979c3f707d20fcc64052f18a8e167a977c12f02e14b6634892d8a5db24dc37d52eb8052034c8ef49a594e226924d4c9df13514ba614c82f6a5cf1d3c12a46058c0a1aca972c7930ff14b8e05980dea58f4b1c37a52e1925a1bea96fc0f7006509ae233846b04d54b7623283daa5b71c3c38887f8a5b324ec37d51d585ee23748ea52d1818a33da4d0d2d11341438e3ac875b21c54b5e36a820aa5ab04bc0bb52d38166038a968ca93153147c68f886b2a59f08ec966c77904d54b2e37a92c98d5e1672963c4970d861b1426149d39542107c4ef89d2a58b0ee4961ca9b137f2a344df52c1892e1d2c26186cf0c2a082290ec46b243949be937822d0452088c62652bf8166038295ec5dd10a94aee4f692b9952229da95bc23d053e00ca95ac9010ff124fe49f89eb25614ace3b392b18922132a957c0570c354ab6248807109994aae5328a78a5530d8421652a783be49a2952c05702e54a8e11d87750e51252e4cc894b13e6133a950c1370c7a179294fc77500ee099a94ec93f13d6132a94dca9112b54a669438a06a52f27ac5478958942b2a3450a5295892e14ac949c04d09814a46394884f0d654a3e02b84c0a51b114c23c528b891e12a2944c491098d4a1e54789eaa50b01d404f4f27822e04940918f269edb070c0db81cf1ed94a0e247873109f212a2940c1c70bda329293fc5470b0549f6160842ca4f7212c359527990fa23b28ecc12f02e503a6237890881cb039400c80e88d3f119c8ec456990f221a439445638ac61a7c2b452778d6e198c37652758d9a21bc4785273925249c62318908a4df49bc62b8221192549be10d822719d549b636888eea4d715343f7890908521e720bdc8ed11de21243a2872882eb05d400d817a891b08e4025874d071e094a245c48d0842122a053c0a7002e0292934c0750149250e02b84bc928300544a18940a4cf22344835265a39a28f28fdc34923f548d600580012469498e236890aa4c31d0425d525f8e861e3292ec23b079209a292dc63f09bd496630186110d65495e3b78268a4ab08ec3b78266a4a70da42165251893214643b684dea49f015c0bb4947928e28b4337524d825e06aa923c497248d492e24b823900b200ca924c5db0d651c7638e870f248f130c2e284c0a48b1d1c2bd84baa4031b2c3594009801200049004979952225e252fca8f14bd490e4a58a7aa483163432286b2a47f1d3c02c84bea47b20dc1ac52058bda00240009204a4030544900866ea477188c337494f929e25f291cc0bb006548de17f82fb08594816337920514522a440618979029948d63379203095548ce5328a2ca4631b142a385c70b0548be3a487c6a45b1de4134522b847609aa914c5d10de9489e0808318a44b11248e252238a9602ea910c16d02ba00ca90fc15902ce00ca8e2c6cf238948760808216a4371fdc484521984761dec13552178d8a17442c15215887a121a909c441091148464f3920f94ca25ea52eca8514b94806900897895472a14551520d9522278a905c77b04d1286e54b8a1a94472a4c4d04a1f9486288a4a8c951143d270e5118a431385482621f820aa40f1b442c4520580160004253866f2407278c900ca911451037636980dca3fb1b548fe51ff93c62a4452851fd889a082a537ca6f10352a5614e8314903b2074537ca95152e29aa4a9c95314dd47ee21e8482a3f310248e551f788560c728fac0d9041547ce11e823f08590b7614e82dca3bb112c3e288f0931311448ee4977952626224aac95512ed47c609b8214a3df27644d9ca931365126e24d849d0d6547b61af837aa3d7176431a51e981b6091c16f51e786c2479614e84430859478e2228161041147868f0821d044e2ee28f0cba10442313a8efc20b040e11140bb51dd86be0ee28edc16903e147660cb8214a3af1d2c26049dd954211e44abc95713b9291649f8a450e19475647e91d3953a26be53889ae93572a5c4d551d1825e00ca8e7c5db0c35473654b8a94a39710ec24140dd81ba4726224820aa38f25544c751c582c608228e1c54d0b39) (ReplayFast.packedGroup 6 0x4dae826827b051a408c9b59038a703151c2d0523b908a22245408a7f15222a3c4f18a2724754dfe417878ca6cf232445b88c32112421c84288f5108a221291dd23b265e4d9a9becf5902063c3294dc3a9074e4a6c843537b837a07547eb930720f94de64f185ed152228a433953779efa4dd60968188a6e7045c78653078eda126428e9306a6e3046408190391eb24db61809254a6d74954180935b82163d6292dc4990e7a014c28988878afe12fa2bec57d0ade1aca3ffc4990ed6147492d47dba1061f563af92b0899741fc3ff86fd0e021cac9ad90870faa4204265904d119e232c46287db20fa422484290230e6e018c82f88870eda1da48369083269218a447a936c910f09dc81c882f00c61e34289906d269218a44f989ef14762a1454489711112220c12c88f311ea420c3c988868fab4d6c39990851186231483e904d04f6408c3b787d526d641b29adc8ab26b642143999080a6df074417ec6e90ce10b0617e82c101720a9a9b6c9f3157e220a996c737210929a6446872887af01949a443d187a20f5c21647ffa0fe1ffc39e935b0996413446788c520fa42143ed902300c609dc81c882f265a417c534906d0eda4d56289878c94d31ffc9ad90870e7a132c82687db20461d9403188c5210a21144659089119e41f49a4862914d227cc3b48a3b21062a2447a8882a65b00f4996932e94d31ffc39e935b099641343ed902304ee40e441790870eca018c11b88c5210a21144659089119e41f424893490c5227b44f989ef152228ec5428a47151225c4386888311121e3c47988f504b2420c443c7f9060e03d47ac47db918a4214467907d210e08ec3b7826924ba0e8c2038fd7037e1c2483684990fb6417c28984df251e4c8c64c47db837e01844434709837e1d8c9aa44cba6b6421c39e827b051a408c81c823b0ede09a41339343105e0e8c171830121061e347ac875d00be132c83e81d526d641b4289905f007a025c4ad8961152227544f18a6915164cbc84288bd211223d444287090fb5132e9a190830eba147446488c320da42248428491099623d442289f3157e22129adc73d0ed622dc45c907d209a09ec14681d526d6408c81c906d047609a41ec882f26b63f5c3c689e300c2144c548905f12b600f404b527d93aa2a2a6a5ca91148e1c32613c7c711ce49f255fca3b1511217e11d82688fff217c3b6936d210e1ffc811876504f609dc8269039119e232c462907d21124214422926320be144c3a0878d157e4bec41582592106309c47a8d4aa4c700f42f5932f10ba490e92189e8957f211424c84df251e188c533c85d111229d45478a7e8fff217c9b690870eda1264840823b04d2099c1d1846526de41f43ea904d118a497420383c1210a3f5c422862d037e2afc82f85130e821e345768a668fab1db411d826705c6421c14681d520724d0c18090831eb2017c3ea905f0a261d0461347d58eba1e4401e809712b6258454889d513c629a49979085117a42243ff88f50fa9309e84190870eda1e3441a9263211223d4613536f8eda126428e88c91186233c26f864107be108c475536d8eda126445c904d04f60a348119039047609a41339343113a224417d84df0f124d764458728a65b278c548895b03a2025a55fc1bf00c2123c01e809712b625645488a8f13c625fc99784a909560624842855d0bce17b40958f0d1efa013c1c8803302f202d4100842c910f00f49978887012d299e3fd82e30fda420c3c8875d0fae29845488a47157e1c3242fd08120da124442f87530ede1da43b590232106421c11b827b0f22413446788cb118a41f484490850c5223d442292fc90bf0194533907d26d6413445c88c5265a421c84290230ec64d24314884513da27cc5488a3b14ee2a2442e885f1112179c2f585ef06da0ecc82f8f7d1fae015c9ae536b80ca124413d828d03aa408c81c823b04ce4d0c171830121063d643af84cb13d627bc5478a8512b225c404b800301e5299e0328491119222dc4679089210e41343b1827b051a408c81c823b04ce4d0c171908309961e443ff89f30fae28ec533536983a241f29b3c74120bd4d5603284910c5613344f589f1151e29944ac898326a94d964f692b2a65b0194248823b0ede49741348fd707460f2c84393110c5e27ac4f88a8f14ca25644c1932d20fa06fc9aac097000a0622996c06526aa06dc04b523b8eda48ec289905f091e00f4996523b8932137c947923aa6c7421445e86e921114a3e2f3928e85cf0b9c17290830b363d629b0c7930f8d4d7e1e58268a49b0764926534d892e4d329aec1d925a94a6e3248fd6a51f17ac2f7905f251e3df2445c54d0f39221e94d89e28e0b222c3828886a6b71db424c889d1156137c842851320be4d6601e932ea69b015c9a653578ede49729aac035007a00e47be905f0c1a125c3a0934d8a5213029a4c4910ec618a4266534386064952871d0390606099a088c11109c2438c734807900ee41b481184f120fa4d4c9a0c27d2099438e08584f51eb201fc8364111a682420402e93491cd201e403a807700e641b47eb902321c63d642488111207209f48269343014e14ac83e862b099a27cc51d899914ae1e04405934d090242229a9c1e9014d4d462378214a69f2114444534d846e1fec405835921120b8c12d934b876622d48435341a68239a49a4c10b1eb2)) (q (ReplayFast.packedGroup 6 0x4e5a6e0c76d0932148426f8685014d29ee0f2938a8c43131c0448e6920fe41b4248862114f60e8404e907d003637049ab9331204601c43b384cd13da2a444f1939d118a42126e0c0891cd241fc263862114f602740248f7d074241f48368fd700de06d49c24a7ba0da0224734907f098e18840ee8fd700de06b49c24621a0da413453d8dc11fae029404e85350a5a012483e905f1efa073498986212045370603780a5013a35bc29a852d009241f482f8f7d038218ac9cb4a7ba09a41b40d68a7b0a6a14b483e905f1b82075c7be85ed2626408c9cd9087116222ac84486fb210a0e7430e86e906e635d2989c49104761dbc13483a307b2421c3b18629145d37068368a7b0a5a417c29a907d035a41347eb806f0c5635bc3c28dc10ec61d7c843908311624c4c3b39022a62741f484486e90df641b47eb862b209a08ec13493892686122c81c84751b65370624884cd13d64d8c5479087144e22ac995866e9adf0e8c1d3931294f706b48268a7b1fae077c0eb907d0142011c786811d020a40e47ac936d204635bc9d24a7b835a01bc050801d009a012482f8f7d270e4e4c83e90230c561dbc13483a3272d131e0448e6920fe131c24c876d0a42137c9d488cf119622e4462907d210e42144228dc103ba028c0268049273a417c7be89e90bda1cdc51d8a7b10b93706844907d1fae193c35685db0de63704051804d0092417c7be85ed036a32626e0c1e31efa17bc3748dc0a753148482693a9260e41f49d780a3009a012482f8f7d0bda073464c886f27194ebe3b684990a42137c9d4904d033e4eb4811929b18014eb611d920aa75341343b684990a42137c7eb93a901460134024905f1efa06cc9c688c3115641f432785ed0bb632629d4d3a92757012405053a98932137c34281eca74f075c051539987c206e464144c7811239a483f906d098e233c45c88c520fa421c8428629108a4e647eb81dd26ae408c038934913da2a444f18a77273a028c296905f0e6e17ac42e539d806a0134997905ea7331d8c248806f262227cc51d8a8911120e8c1d99313a04608ec92b44c7a0da4134989939d0f0a14d4296907d098e408c0e993990c424e86024809c8c43417c83e904d1efa17b49d09087115642141ce837318ee187630e86ad0c414e863b384910c520ea451744c7a09a074c11d826907b2421c3148763074612442634a2f8bda010c3378a29145e2a4451d89e3151212ac3808888a73b41b49899399209a4e7483e93a12046028c0248f7d039a4e3445593a5a736421a9d1c8910e514e8683e906d04761dbc13480a307b20134024908720be3df431485ed039a326464d939f8bb6192a9cec491116e230c8439085108a028c01a804d0092417c7be873706e617c4255924310c14e6682681ad03be075c83e8f7d2732408c9cd9087116222ac84486fb210a0e74374837317f14e6e3b380710c520ea49b193489adf3df483e904d116222ac84486fb210a0e7437483731add4e660ef907d035a124411d876f04d20e8c1ec90870ec618a4263c4c726c727cc4f58a3b151e2a24513888905fa21149cd4c6188e60ce464891fb18c14c4e8368fd7262614d483e862b209a0704296905f00de12449cc90230ece13344f58a8f144e19bc33885eb26c54e6e84288bd21114e66989906d1fae14d483e862b209a1e143c5823b04d2099c9c4846518764e6481c936d04214e662398339182a47ec5ea5397825a17b40c4866f130a4e564ea8a30a6273f5c8269313035a06cc7be938b8092028a989cfd7209a41b49c59023074e4e4c64183e1116e2274989907ca72741341d3876700de12449c8d38720fa4e3e31584cd13e229944c1818aa7173f5c836823b0ede09a49c580a300924e34461907d27124c4a9c6cf7d209a42141ce837318e94e2e3b7823b04d23f5c836938720fa18ac6109389913a19429c3d04d116e230c34281e5210e42141ce8f7d0c5e0dcc6b65383838e3df29bfc1c720f94cc63118629266206aa9b9c041025a17b40fc814ca6e301ac248862b099a061c4f7800d150a25c4077536b892e13029b4c1d320f94d96079932da61227ba92dc6cf040d48ee4f18a9100e24d92443c0430bda04b4255818913c2132e547897e811341fc26588870eda0224395936b118a421439987372102417c289925b1e1a04649bf9038910f221c91d904d119e4da2931c6b10c9548ee0e78887a0da0194443907d26d6232c45c90892706421a443c0890e56230c4679085209a1ccc39b908120be14a44438f0d26e2352613d9022910f125c0298886957f27cc55f8888861f1834307932d20bd02269b9808f011a4dac467907d118a4214044938520da22e484388cb0eda0c3c81c938720461d94844923b0df6042c3748f59271209646a4862324c53526374884505fa28a45178a911476278c544932f1106417c47a851321060c1c6a452638eda1264843884524c6137a9c4c8b9210e23148428845119e41f46c692638a26498c82f523b9172421c467907d118a42149c390230eca1db424c83a3080a48ec311862d09be3f5c3c583c707860afc1ad53878eda08ec92e934304d23f5c84183a30c5a1d7491d430fa10e4224047834104ee04348118f590476099c134830f0626101c2028905210623d464b53859172421c4659089119e41f49c1d3490c5227ac5478a2705f9) (q (ReplayFast.packedGroup 6 0x1db404484e109321f6403c84df2536188c3ff90870eca230c842884511122a045488a77272629ec82f8f7d06e6271a3ecc78f26de408a3c7d04d20fe009c3b684990112138411d808509be188c3c7907d1296099c13483a3113a421c3ec9085108a298c7be839d039a0dcc9948f7d210a41f482f85eb0c3a271c63b8a7d033e27547eb897d2709298e04293aa8fb30b8c83f80270eda022427088bd0e7e42243c687fb0fda420c3ae88f50e0a1f64523ca8714ca298a4a5c02720fe02148268e691602009c826878f1cd231e49578c89210e420c3ae9085108a41fc83e808909fe417c3a08027010a4dec3b684e10932137c3118889151627544c2894b0bb619142608fd700ae01849bb494b804e41fc04484e1093241f427f905f0e82252c83f8027010a4db452352afa0fe0224013808509c21db424c84df24af22749d64c79a0fe009c042904d160241fc4559087117a42243c7907d011213fc82f8741004e420c63c8c8987464eb263cc8f50eba41fc01380850eda0224270849909be188c3828a8714ca298c92a878d05c61fec3ec478f804e41fc3b6808909c2126404284df209a4c1c46488c30d0a19dc7eb90850f1e39a49c98a7b20be3df41ce8373036617c463b478fa0fe009c04287ff210e4c1c7eb83ab210a21143b6808909c2126426f863b0c4608ec9bd806118f2420c3ae88890f1e2a2c82f89d5139226149bb478fa1064214843884520fe123c39b878f07f61cf48404c79a0fe009c0428b01a686291e14690388f1f421439b848f210e2114844907f004e1db424c908312061d7447a8c8916024bf43c7872906d221524a5c5a10d5e151c25f92af24c10fee3ae879111122a045458a9113aa291c4c2870d00220622013d07f20da12441fd805d004e39a403a80771fae408c3b3894b209a233c45c88c520fa421c842862b076631e253fc82b0f19252e83683fb004e39a403b90230ece08dc0398f5900ea3f5c02e849120fe0e9c53f87690ed6420c84382ef0c5e252a53fc3fb004e39a403b902300ea3f5c1d3906d0ece08dc0398f5900ba124404484e120fe495c83e84e50c5629fc82f90390e821e34415908305de252a92bc3fb004e39a403b902300ea3f5c1d3906d0ece0174248907f116e230c84390850c5e31e64228889271e2a1a013c3fb002e009c836808909c241fc27984e920fa417c46788b711861d044e484c1209a421c8428f7d073a1a3c33b81c906e609ec63c90230c5e02047eb4a7f87f601dc53f4a5b9522296a1fdd06d0112138483f83fb119e232c45c907d2112421c27984e50c5239a482f804d014607742038fd70ca21bec3748d9717020ecc92b902287f741b41fd93669297252c12d5367811241f4272905f09c213cc9908e6894ff09d48114a798a8e1aca23ac7ab0b0d0fee826906d0112138483f88b71192230c84390850ec621149c88e6907f640e453d8f7d06e64e4c82f89c714ea2a3c53f84750ede1da4811908307524d9a23ac8c3210a0dcc83688b7210e1d8c2488475204601c41d48237116e421c4619085108a1cdc4e38a7914ea29945478a4b132e29fc386825b26ce22143c782e3210623cc41587f888eb4db49a185a287f741fc464908908ea09d4811876f20fe22dc84388c3210a211404484e1047609a453d83a31efa0dcc1fd89c720be4e4e0268741252a1a3c05149c78e6e17c443043fba0fe230c842808909c229ec7be837314ee2a444e383fb035a02929c8d085209a022483f84e920be27247be839d06e60a3481c827b20464224843808920fe4d0c92a908305fe23d4482809317f94e3e53289f1099d4d36079896d951e25b24e4c7410c1a4d32263ca971392107a044d07f011201742638085010601e48118fd71cd24e3c46788b9118a41f48439085037e0ecc3b2862d108a222454589d5130a062a9c7c085204601e49b7ce6904f64132263c08900ba41fc83684c726de01d403b8fd720461d9c46788b9118a41f484390850c564d24422938987662afa9b8c1bb26e14e1e231892709114e1609681b50bda010c0a8430f861e4a5482f536fa0fe0224263906d1cd2233c46588b920fa422484383d70c5227ac5478a2726dd4d8e0e585ef0cdd4cc60858096a6574d943ea4d6f88d608426a4c0391ade025a263d06d0922017482684c700ea01dc7eb9023074e1d9c6a4932b20fa07049c7532ba04641347eb83a70a6a22dc9cc4d4980ee408c3b3904d00ea3f5c1d3849100ba06b404c9390898f41347348d49209a39a4836932b00ba020403e8fd71eb2042c836907d0c5639a40ea84c7210e22c48449331000a4c2c3748985272a19c2998c62b03aa025c4b089d514620bf2995d04d265602046a4532ba09a124402e8fd7116e230c84390850ec618bc1d59311263f211455f481f8e7a1e4c40f87c6a62f1bf49584d6f92c227544fa84c989221322384c62f07564c5a310d31f0309131e1d58708811341fc0448e69098e18842908d6f118a029c0509085035a07740f481e3009a011c7eb907d1efa417c786939d262748449b94d6f8a4235bc0525205891e07345174d6fa09a35bc983907d0eda126429084df0c92421c31181ad033e075c7be80a1275a0134811905f25361d946e0c48f145d35be3b684990a42137c3118fd71b8241f482681c1014235bc0268049008e417c7be8f0d240a) (ReplayFast.packedGroup 6 0x239c216522d857e4bda734c23b07b248b23edc23b0fb61f54133877521053526013931b0a564e32531d04d1efa41b4013812d0e12421c64d902300ee298c3214c9b84fa004a531d06d0ef2298a384c4910e11298e11d826904ce0e8c3ed897193e229944c181848c8741340098383851e40e20f3c23b04d60842046c6b10ca5009e0098e690526413401380650c8641b2013ce6900260a4c826827f2046023404283fb004e40e411d877b04ce0c0490583c50421044617180f2811b004c8368759092239a427a81e70c4613344f78a8512e209fc811823b05264134013903902223f5c1e4808104c60b8c1808f5901ea023c0468382822339a40db801320da1d642488e6909ea079c31184cd13e229944c189eb151e25644f68a9113c609fc8118a6300fa04447ac8097000a4c2a531c01320da1d642488e6909ea079c31184cd13e229944c189ef150a25c413f90230476009c81c8a630006001404681890746098c171830101e63d62531ce69002641b43ac849109ea079c31184cd13e229944c189eb151e256413f9023004e40e404b935b0c4608ec180826307170e8c0c54111802639a413f811120450e0e83680130eb2124473484f503ce188c95784cc8223005c03e811126f9079e0098e6920da13d413f902304760a4c82680272072079c1e4808104c61f6c4f78a8512e2009c81c80131cd209fc811808104760a4c82683c904c60c047ac82e3021603d20f3c0131cd241b427a8759092209fc8118fd714c601f47ac81e720fa06fc31584cd13d62a3c0858959030e001404b41e79cd23f5c0db80131fae35247be8e690526413453181e7268a4214397802320da13d43ac849104fe408c0139039259a18349278383071648dc64d83cb210e4c44317884513e628ec466869114ae2a248448ca70f02243c44143cb84760f2c3bc82649937079c64d862f14ed4b367348013052641347eb8d491efa079c13f902314c601f47ac906d09ea1df482f853b007a326c966862f210d298e7eb80131cd241b427a827f204608ec149904d004e40e43be8a6320fa14fc98a840704c64bf617f83010421298e73481b714c54bae2a3859c95ef08ec1348267078248da531ce6900260a4c8268d491efa079c836849109ea09fc81180a5210e4c444f88a65130618bc11d877d15ee326c29d860d00ae298c13382630e1e0e8c2618189025600cc0b9929b8da64baa531c0131cd209fc811802714c640e26a4c0131cd241b413f9023007206c494d807d1eb2352496690869a93004c734827f204601f47ac8017036213d424893110c5e27b46a48a910206278c0888f0ca59b004c73484f504fe408c11d8293209a009c81c83cb0ef209943ed92af93d62a3c4ac9330a53739a40d8812d002641b427a849104fe408c11d8293209a009c81c80a5210e4c4431789f114ca260c0c483a314cf299c13440a584760292947c80320ff23348444a139526284a6acc48f0e624c7263cd087115e42123ecc4910fb131de30186b28c2749ec35981370bc91816309860494c70c045314b018be22a2e24784aa94ef22ec84342c18f2e0b02533c2630eea0c042d14a638606168a530c08104760f6496647db86061f6a088c027207239a4009802126724cec0884a478eb24ac21fdc23b07f5217646090888fff03e401947d98c561332013c0271cd1190e03186430476408a3e9c23b0796482a3b2c23b07b2482a321c06300c2408c7eb83fb8792482a173c0b70d6502963bc935e81130e8c13440278522004e83f808909c2009c32188cf1196231483e908900263f5c04180a51cd219240ee8f7d0146013482f861d0df61ba494040a5804e0224270907f0eda126432188c5210a22e48438845014a1d944659089119e41f427f905f0e824a3c3c687fb04ee40e4415882f210642043c888f50e661f4c42e92b914c1004e321907f118a421445c9087108a02943b288cf20fa009c04484e100da18b41d98889151627544c2878f1efa004c73480790c91004e17390390c8641fc45c9087014a0ecc3b2806d118a421442288cf20fa18b44448a8b13aa2614013876d0112138427f81bf20be06243a080130f1a20ac417908321021ccc1fd478f825a06d40c442e7814a01b4321907f1172421c3b28237076623148428845119e41f43168889150e29944cb825b05ce009a324c1e327151306041930688eb1264041864909bd0296321907f004e1db404484e1204608ec042826908ea39a420380a488eb190c83f80270eda021411d826907960224270849909be4974467907d0c9e13fc35686b10bb6178482f874109824984394878d00a611d2321d07f004e1db424c808909c241343c790230fb201e426f862325361ffc83e86430e561d0439f905f210a17ac5239087108a1d945334a478f1e408c826907f0c861cfc84287ff20fa1d0482f85eb004e0224270876d09321f6403c84df253622749d5894a8c8741343c79023004e41fc3b6808909c212643ec807909be4a6c3118643210e1d9413a878d20721fec417882b106a420484190890f2223d43828a470fa5190e013808909c21f6403c93ab0ffe41f401384990112138483f88ab210a4a3c3b687d900f2137c44e8643209a1e3c811929b1296013494984bf12fb1b2c30d494ba10a41347be839d0c3a0dcc6ac47ffa09a1e3c811802720fe)))) (q (q (ReplayFast.packedGroup 6 0x4c3ad8013004e145482f873109c2166c84187fd0f0102b6036930b015e02b40c286270c4a0eb41d886ab083e204c51c49eb8c8641f401389eb03c63df46a4806d0112356603c80a09a93009c02680471a92417c9898f0c9a93009c0098035009a417c533c4fd1ab127ae053802687c702241f1802700f2004c32480a31efa013482f8887891e1cc427e88868c8701b401380890a3e4d4a1f1c49907c6009a254c013209a190c25443e38c4618b41f19086859f004c3fd87fd1006420484482cf08fe0d6a321c643047602243bd802700f24bf4133463f85ae10b21c5c0431ab1064628f84990c7e0f8a044c089032241f41c593828fb7013429b438b87163f5c013804900ea1f6a255c6af0b3d0e2e0c8907d03760222187c279207106460138191061e13849a9430f83220c3c009906d0eb2124401389eb1efa0e2c7eb8a8920be010c46384ab210927ae0c88089035a009c024929d071706441c58d4920d9274623291e6832306441c5c089035a004c8368027204601dc93e838a93370134051498f931e107c409ca4313a10e2e811838b1025260e03b823b253e1dd41858311251d204e0138f7d009201dc3edc089035a02721c5d0230112004c836875907161f6c4f98a3b14ae4dfc8118013061e1e0483f823b004e004c40988032072420c181929e8fb7009c134908700ee02240d6801320da1d6424884cd2622188c7eb83c914cd0e2e04481c520990c3e01380130e5e1cc4842931b20bd09a603b80a4831727544cd40898112004c01387db03c64134254802700ee08ec009906d0eb21244187907d09e202243ed81d71fae18ac26689f114ca260c0c58779071609a20c5c027061e41f4009906d09e202243ed81d71fae18ac3ac8491099a27c4532898303c6413484383ab03151f6e3ed801320da0c3c83e84f10eb2124494293071fae18ac26689eb13e22a3c5328a27130619c4374818b26964222983c02701120124966c07501394a160c887da9937188c0d547db8fb6408a540c0ab01e1261623582168fb7009c03b93a101110c3e044906d004e079464d84e10026139c82f860d250a3f5c98d9085061e1d643ed9023259a413445d90870c5e0ecc4228985111204ac540924f15220db498c52cd8026326c27087db09514a1602492848fb7009c0f280490fb5152e2a58586a51f09a41e0842c9937009c0f28049251e408c64d904d1a924a767eb8075025e4c3c340868b249a10040bb528f804e01dc0f293a098f306ac42ec467042d0c3e01380130e561cc4187470183f2032a044c85d0e02408c0448f7d20da009c63c8fd703ba4a3a63cc01309e21d64248862b099a27ac4f88a8f14ca289c4c1866f0f1e17bc1d98c78a51f004c836885d09e219540448f7d004e1df403a928f210e22bc84285ef253a4abe026809ca53b14dc30e8c98a51f004c2788629269227ac5478a270cde17bc84282fd91820bf48444a778a8e161a42ec02720fa004c836885d09ce417c98d908501121c048118f7d0eb22a247eb812d14ee2616422862f076626124b8c97125612176044907d0e02408c836885d1fae35260098759092222ec4639087210a21143179389262121768368f7d004e004c3ac849110ba42143978a8920be010c255c5f109552a26026852b261d21764638088895712ac94e89e08e0302247be801320da1d640138077014a421c6a4907d09e218a49a489f313d627c451d8a8f14ca295c5448a27130619bc2f790850e020e8c1e4878f1fad1c060138077014a421c11d801304d21dd4841885d100623d43c0870111053526013808900ee41b400981e91a9249f627084e70146013482f4d4981123df4836802700ee0294843823b00261d64248927d1fae04b4317931113e627c451d8a6514ae260c0c483a304d21dd46a49082a4fb009c0f480770476004c3ac8491079209a43ba908314ce188c26689f31476295c6a4c8c7210a1cbc947878094cf009c421c1ab00360272384c9ef261203d2044c08905ff408c0c8d3410025022683682ff0026413483e84f11efa1d642488027047601dc0c88fd7025a18ac38484cd210e27c43bc80888323009c03b823b20da0bfc6a48013209a41f42788f7d0eb20a3c7349039210e18a49a489f313d628ec5478a571512289c33782fd0bce17bc2f69089210a417c3a58497009a130c53383a307aa0f3c0c8888900661c0442187810ff649f41ac835508fe4adc216527d8a96125c11d825f06060bec1808729017615fc3ce4a67804e004c147903900ee08ec5334d49a0fa413400984a9002613c47be87590922009c11d80771a92421c3bc927d1fae18ac26689f1011329944c180890f1d49f67be8d49210e009c03b8e689a93004c2788629269227ac5478a270cde17b482f8027009a309e03b809c85ff4134009906d05fe1384273905f0952009c0268a6380ee02824c2c189111249f44c247db80ee028a17fd04d00260bfc254c27d20450bfe7be802714c63f5c0ef8d4920be010c009873100ea41b43ac84910c864abc3ed89ed13e62a4451d89e314ae12a425587810aa217c43fd9085184e08ec013807504c60bfc10b52af804e01d4734823b1efa004c8368759060202741338263008e1dd41ea8f0d21064b240fc82072562242c62389f318b61f3499a4c2787aa0f3c9168f0d0aba42043a28c270f2e) (ReplayFast.packedGroup 6 0x168c525c30314931dd41334a43948641bc2719060948713dc275905c9483409413e908a94773dcc0fc8f02947311bc10b414b829628de9078014946b1dec25d4a338226049c7a84a2f8eda12ea516c4ab0de9184e24d8612830f01bc0c34a19838e4dca013c497004d282e023809c940701cc04e4a018ed229fa4fec4912621277e36991f483ff07cc0ff44a7891e129a4c4c3e71311096e11b825a899b124426648f991ba23e247fc8dd11fd23ee46e88fa91ef237447b44cf8922133a47ec8dd11f90e2e27e838a938b277c4e249f9948629024fbca43143127565218a02929727544a5497593aa25d24b5c9d512d525864ea8960929328ec4a449f3947627ca058ca71016127ae5388a0093d329c44fc49e3951a27da4daca8d13692676546899c908f2a4c42349639526258a4a2ca931289273e54989fc92f72a5c4bd49bb952e26ea4e6ca65150d2656532899493972a145054993950a264a4b3ca9112cd24f6547893c908f29cc423470d949a1c324ccca4b0e1925fe524870c8d5728dc355497b94661aaa4b1ca350d55107e4e6841e929b273c20f49459396107a058c963016100564a28014927b24f400a4949929200524a5c94d00291f5603587d4928719d4981472581061c921d0c1e907410f5e27983d6910f08e4973484384764a7a409c49d25411fde03892b28c87125c4a1462588be47ea308c4972489179624b926089bf020492e44c38ede497a153c23d054d099e11d826684cb08ec132425584720952129c23904a5093e11c824e84a308e412842638476098a25ec497097912fe24b84c28977126426f436b847e0daa254c49d0bc9093611c824c88eb125c25f43e3892e12ea1ecc0811cd10f1e3bb8474861f02049ab42c1847a0b0217ec07d26d90b860429218859f125c91f40ad8da24772044c06b00e23d3a013c577097d004e215842907b9002e04480ad004e002c03a82cf00261df493482e101390226056906d011201c48118027001601d47349087059e01ac7ac80130efa49a404e801b009a012402381ab0a6e3df478683c907aa413414781c503f240e416d83010eea420c964890b040e316c5ca8c470d2223d43e6926f211224e462c42e1809a1a0429b42cf815a41b40448071204608ec0358f59004e002c03a801303ba413414790390602065c13140af831e00ca056c0ad004e002c05783fb209a0b3c28f9368859f009c00583fb209a1dec056849900ea137c3209368829b25b44f040af804e02bc28f907d015a06b49c1830f004d02be0579022815b009c005801305fa1dec1fd904d05c2002c056802700ea126417e877b09be190483e83fb209a08ec009828f059e482c81c85a1079e067c1ea86af0a8e0534051922d20be0124786820709fa3df41d8c1f9189d0536056800b0ef611d401380750932137c32083fb00261df40a688d685fb0bf481143ad80ea07740514383878e085a17ec0ad015d09ae0ee9268815f002c013801304fa49a40ee904c815b1264013800b00ea02b4811823b0ef602bc024812f006609ac07b8216859f08ec013800b00ea004c14790e2815f009c28f907d015a408c3bd80af0026145482f84e11efa17b41c589e3152228a43378623059e41f482f8f7d0bda002c01380130eae1d54843908304d229841ec87f71296212445342cf80260e2c4f48a3b14ae1dec11d8731004e002c03a87812416099c1fd83cf209a0a3c81c8303246e0b3c84140ad804e02b417e830f80920c3a17ec4e1004e147c83e851520be004c3ad8237015e3df41c589e9147626641c1825b00d23d6408082fc8707138400980270a2a417c398875b0a3e41f47be838b13d228ec52b87810ff609e481c827d209a1344056800b00ea0b8c187801b05fe06aa187c027259a002a17ec4e10026009c28a905f0e621d6c28f907d1efa0e2c4f48a3b14ae1e043fd8279207209f482682fd05ff10141ac40af815e322481142fd815a004c013800b00ea17b41c589e3152228a404e866f0036326a057c4d10746009c0058075108602b6009800b004e07749a0400b8016413401380ad1fae004c057806f00ce41b47ac877b05c30e0c16dc07704760c0413341fd85b6109417041fb8d5e16820a6c04d09321d2c94984bf0c22180c53c40af8952002e013800b20fa07a40a680af01110536013800b20fa07a47eb806f20da02be28f80a680173f5c0dd80131fae02bc0338f59015a009c11d807700de41b43bd8267060240e41899083100e09a4843862d0eae002c05384e10a2a417c39892350f0217ac52a908514ca28b417e400b815a009c11d8fd7015e01bc836920b074601dc0058269210e18b40f18f7d1a9202840098757004e138428a8a2f20bd02be7eb81bb1fae009c0568269210e18b411d808924160e8c03b80af07c6138428a905f272e4e847be40af815a009c11d808924160e8c03b8269210e3f5c316801303c63df4443932720bd02b67eb902305fe190c83e81bb004e3f5c81182ff015e3df402480ad00da022403c809c815f01b404480270c8641f40568079004e352404e40ad802601b4044802713d6145482f848f09c2190c83e82371bfe37f40f1809b1efa04b42f6838b008627a44f089e714762a3c5328a57127a25fc4bd801526e605340548f0d03ee07f40fd80df015a3d64057908105a20c3a057c06d0112)) (q (ReplayFast.packedGroup 6 0x4772788d3491bc318a4916499183f6154c32a853709c2002c4c89027204201ac3ac92b113de27c494389cb2466293c39690290e8e013408986e70b7e154425f85e70ce619ac0e981bb038e18a480e8fcd1ee640bc03a83cd249926460fd85530caa14dc270800b00d226447c190710fee27bc4f89309139648cc08986e71bc22a0482f8fda950301d45058a811e21420636388e89f07002c0fd84e114823e0c109505f837618ac3384f898dce002a7c1c04d00ea282c542905f0fee27bc4f889cb24661b9c2e185bf102220342a88a8d1f0619cc33581c70c523e2445a8f869f07179c25f87470e963e0c2f790a0a0bf2a145468f0b0156195481c806920be3dec0e3803f12d6438c2a8855b144e41cc33987470bce12fa6f1c72f0f0126462a981fb0caa14dc270800b1322414483887f713de27c44e592331bc6013408986e703a616fc33886730aa218ac2f38fdb097e01d43a38a0b212e156c7884de38fee27c491989ef139637860d6804d02261b9c2df86710ce6154431585e71fb612fc0eb874b1f0217bc84d499183f6154c32a89910a6d1cb6396880d0f01283e61d85af1855264600581fb09c21b9c089806904fa412c3fb89ef2612272c2e185bf0ff62014406855120aa414c3a387930f8e0b445408f068aa707ec270800b0a3e01e428a85531e9e409c8128a0f14163c0c08486e71321283e0fd8515203e147c812800b09c241944f2cf7303ae084a4c8d01f1e063f5c840455383f6145403c851f09c2002c2a98f5d1eb63d5413e8f530c4e282c77a8c890ab227944e58a852669239e1e181aa8c4f078c8328f4a8aa707ec28a80790a3e002c03488e70aa6422c8308a4114163c3c0848c8913c225b4826455380d207ec03c84e10016283c5208a0b21124cc409e8a850aa63c4405585590dce17a6078929d0b7d154e03490831dfe378c6f081bb045e25b426580f101ea003412c8184845f1b9c0dd8991140e289c118822f0b7e19cc33884330d8207fc2a985e90c4e4d0a99ac6e70b7d4cc603c8a0b00d208dc9988fdb1f024cd478853318eb61cc4994920d14a21e0499881090b763bfc77c81b526714ca61c59328a66341948418ef8a11301e45468079141601a49988a8514164222998d3311e2142260a68ef920cb1b9c0e39338829b02ac0a68c889a93352404e4a0f80d207ec28a807909c2002c8318a4114163c2408480ab141e3f4c0dd86e701e225cc4b69233140e19c42e1862d102241a445a906a941f01e4546807914163c247bc803f0156042403486e7038e07e44b5855b20ca438c5038a270b8619cc40885ef20d62384833496b8b7e032c4b58a0e9483077410948e780d207ec28a80790a3e13840058a412112239c99d8a0b1e22084c998c559008202ac084933121c6179c2f689651f02032c02481f723b14cc608480ab0ab2438c998533b813a0124983933aa66b010c05585592669239e00581fb09c2145428f8a412112239c109534392f6261a473c1ad03ae4cec7c081130dce010c2f68673145228ac90689cb265e2a2c25385c321361cd42ac87fb212e3c44168835506b62384473934188be121a99dc27d1eee1b9c99cd37907154cd6247812d0bda24f4998c9e1094d4ca66448ef8a64f17bc339531d8a56417298cc7fb10221fe44809046a62b238482153138dce170a988c5510aae038c168908ca6174d1c6445307a60e3dfc0e98f76a60f07140e3904e927f4144783893f20914c0e4e6934e9913010464452fd8e6e2a2a52cd03b0c5a41124bac97514b14b9e02692c98e8211d2959c7ed0b454a8637588cd20f54a7e3ad876720e14a764ba8a0ea51f0a3c7a852858422119c2358262a4fb1fb41335269887e0822930c4610421497e021932ea4bb22c484952459fb218a47f0523f899a48b64f892330ce147ee8fd908aa433119c108520b86c604ea8fdc279207547d67ed8fcd04f23f3a8f3c0470141477613e8f5294c32984828901d04f240ca871c96d01e14226831827d2091421e020875919124d1c266493f808232243ac893ea10b01dc52550838dce1564840c041191216fc83fc9cb13c941f63738670a0db101c1f0505f9e1607e47bd41fb83f6084a826ca811e1d40e6373906e9efb18548eb4c2180f228ba00ad3050029290e98b928a83f73df4521807503f628bc53f8049008e0134610800a948701d40fd8a2f14fe013400d800b1486077c63c5023a042412c13a903683f707ec7bec07514fe352600d8c7895232a44825414d829a03c2627d071204209e481b41fb83f6002c53f801b009a011c62780491843077c5428c2109562a4c51682070c32308c5dc8c1f0cae3c3c0fc8f7e83f729fc00d807518f201d47868a35001629fc00d804d008e313c0ef902303f62a146a44c4f80ea3df46278a3518f2408e0ee81df148329048274fd79e06156480f4c4f989e41c427c905c9efb140c27b90629eb337f43fb4f0d8ee612ea734c759102a37fe9588dfda532170a6a4c6e71845326e40a8809213132262ac92829093236c42488d8989f13b42719062952f2054407909695271ac42cf4a7394e640ea548d037051e41c2547c28f20752a360978c789247248c37d4a878d92081a542c113023e3bd253fc075014129ce314904494e3153c2cf4a6194c2299613e828f203507ee0fd86f494c340f413a9026949b) (q (ReplayFast.packedGroup 6 0x1ac38081fb09c21fdc4f79309031a14d42968f83207640d4373821300d601d45468f75038e154a0c6c1fb09c208bc00587f713de4c24089806b1f0607ec270822f0016022438088e5207614ac81a903d0e621fdc9438a4f13e24c144f7930913da48343b381130f021cb44028811207e4104823879312de3dd40c691f500ea2a320c6c805208201ac07a80f105c60964006818d0c5e41143b8931892df010c54585f126292396044903d03f61384117800b0fee27c491989ef1396044c26286550dce09f429b88e50b8640cc0268551101a204481f90470e8e12fc2f3866b116a29ca172c2e5022a01a405580410ab203cc4b7896d12ce281c06683390b8108be380808903f6138400581131482406c810822f0dce148403c8515204e407c40a85c31412281c506920d12da26541c58f73151a3f3403381bb01ea0ca41184a3b951a4174837800b20723dec5168a3b250129060fd80890e02290429a8521204640dc172906f001640e46278fd50376352446586fa9a9335bc6364c4f83f602243808a410a6a148481b82e5001640e408980750a4214b482e853520de138462781c71a91313e6278d49951a3dea627c0691a91290604481fb148247ec28f8c4e94831c0404481fb09c2313c03c85151bf2002c9d086e700d2044c52082e504f23f6c8318f81037635226fcc00b011207ec270870100ea145454686e700d2044c52082e504f2418c7c081c71a9317b43398a2712da03d2520d035207a41947ba4701801602240fd8d491bf21c045208a608e0314d42969025203e1b9c3804df9948202240fd8df90a6a37ec81d8275209d37ee00581fb09c202246a48df90a5a37ec29a87f713de4c2403581131dfe3e0e17280f49dff13140fd81ad09c2002c3738a0f0aa618ac7ba81d71f9d37ee81a8275209137e60448a609a9307ec0448a4114c214848114a3b89562a4c30c4a0f945a30e239ac6eb0b850e0e83f85c0845f408428f9024829b053428f931c829b41bc28a9060811307ec0a68521045e3d3c7ab80890ece07ec2908f570a6a3d6c270800b07063d34315862120be13321c1c00b03f614d47ad86e70a5a3d542908f5709c201d439a8a0b1dea01042ac8a0f03a6071c7a98f4b07064932507c075132217b44f2ca8d1e9526463399203094d23963fb92990b7d1cd60d681d70aa63d2a117c1fb029a1484117902100d6002c29a902509c21cd47e6862b099220d682f86208e6b07ec117814d0a42408429a90250a5a407c00581130dce1c04270807514163c0c7eb80ab00822a3451d896a8e0301ac27081ad13ca154e02185ed0ce628a4513920d250e4c5c545422f829a154c11745e98bda129a2a9c1fb09c2002c3fb89f1246627bc4e5930913da259c90680690a6a154c39a85e902261c040108017209a4c4407885bf00061bac41a90948e03282c04e8f0f00921c047bf45e98016044c2f446218dce06ec33845e9801607ec27087f713de272c4f892330aa61cd47c485bf0aa2155c2f481fb0a5a148447292f705a218847ee48e589c2002c47281bb13211cd627087f713de272c98489ed241a01a429a809b0e6a044c82680f10152000c98888350b7e1bac84a4835906a283c2ab9311211a02a416880f305c60d52507d28b0e6e22f484847018086044c05585590e011cd63fb89f1246606b439a81d7141e18ac83e4a0f8dce19cc33885eb248a22ac7ef499189c2002c472862b0ce212ac3c5927f141d239677f86e70ab216fa39ac6e70ce619c42f585ed0c523e144558f868aa714b429a84e120c2044c37385530bd23f4c310c1bb0c562e9a2f4c0751a91154e0d686730ce218ac3148fd320d2075c7bc85ef1156419a117c1fb029a1484296905d0a6a1384005855320de40e411785e9141508be05e8dfb1bf201a40d68735027a078c0eb904b1faa0e9c089822f12da132c31047359ef6010c2f68673145248349978a8b094e41dc39a855120e620bc168835b01ca10fc47282088aa707ec0a685210a5a417429a84e1001640e42a945e980ea084a2a9cf0b0ab201a478580ab021217a20a6c1fb0016154c4c8814d1e9e3d747ad8f57253e02242958f5509c21a5c398923b19123bd47c18a4f250e133450580751e9a09f43178f5311763d8a7c1c72d0f023d7c3fd881104fa0b447b290831ea52a063988780829b26442a981fb09c2002c7c18537029a409c810901f00d61d643988113256227b44f79287241a4c245278c890e5a1e0478190290ff60b441aa893f85c603d20a6c4e1029a24fc270929f0fee27bc9849287149e084c0f4806900ea282c5428a8101e202ac78487310f0220444668f14927f41ec08987f713e24c144f7930900d224fc8288fdb03720e9c310493f8fee4a1c52789ef261201a494f872d04fa412449f90530e6203d4168878105c61fec1aa507b8fee27bc984806900ea077c5058a85127e09f4540414d80d24a7c270907120ba09f482581130e62053478592a12112293c529896d139603d42e182e30ff620441ac848120f54226396878120e61fec40882d120f6420e240835a9f071384026852b204a422c837929f00d21fdc08989ef250e4c24527872d211a413499b80a901e126462a981fb0caa14dc4c88f4f1eba3d5c94f808903f6138400586e71f063d340dd862b247d417e91989f09f07013403a809d03ba) (ReplayFast.packedGroup 6 0x14547aa85211eba147c7ad84e100161b9c2398f4d0376099c17182e9210a1fb47a8881505ae32a2239c0771eb60fec5468f4b260e4ce21e8c08900ee1dec0fd826705c6000c28a8f550a423d7428f8f5b09c2002c37382331e9a0ba484287ed1ea2205461d82d78c5a0a3c16b8f6285d3002c7ad86e7141a3d8216bc0a51ea508ce0d68f5b03ae4ce47a54231885a0b143cb863e83cf17045048a07241a4a1c521418d80d61f541749364822b04bc92740f1902a201482040ef8d621682001c00b02260224078826901de000c035807703f6138408a85350ede0c3c84982671fb20b8c1194115811203c413480ef000601ac005807703f6138408a852b046206340f387751086217c17183c905ae39a484e82331fb50b5e03590451f9e08ce520932d13f9079e035823303ce326c3ac8dfe846740f481a90410eb21cc4402933f0fa908c60fd852b01e2000c035800b011213843758231119a427c83590470eb21cc440a933f25610456035800b09c2422c3ac92b113de272c08a909510221cd208ac00b0eb201ac9589287149e1cb484684c5149a40ec40a87810e5e238484840f18016044c077800300161314044807703f6138407885350ede413c1338115046240ec23985a30466425437d848b102e1fb46dc42338ede099c185885f08ca0b8c03588b121261d8c95889ef2612272c52085c31fb2203c1e787d7211908c6262814c822b022403b80f10ede099c17180ef03f614d4001806b0016138438486eb212a01ac958876324b903c6001806b0016022403b81fb09c2045482880f1031a40f423981e70eea099c42f82e308ca0c2c11883d9079e42742168763256227bc4e585c3152e205c471909e84633f6c0dc8a41046226544b941e7a132326c6fe87d481e303bc845800300d6002c0fd84e10dd6427c07892b10ec622cc84e40f193de4c2403584c5011201dc07885a2831b000c262814d01110456077800300d6002c262808900ee07ec2708759256227bc9439309149e04543988781102a20140a6904101e31dd4078414d80ee293208ac14d0a5604520a6c4c500ee4124526828f206904562628077209e293454740f58c2a12fa077c089000613140fd865501de127c29b811501ea0c3c134807700161dbc13382e300d61384373814d1fc249149a489f1246619ac2f588c51fbd0456089800a81eb022403b81fb00061314005865501de127c29b876f04ce0b8c42f823b09c21b9c0a680f50b4628b43f88ad30f124e8a07ac0f5022a3f820a6c62b029a290208ac06b0ec63c449b881d31fa103d603580f520b2074c2a98f8703ae2a3207ac06b26923c444f781ad03a6071c9848a8081df002c089800b03f603bc3738089000601ac03b84e101ea09a408a876f0a5a0c3c13390691fa60b8c3b19370822b427478881bb038e3f6c7c083c9249903d60fd80890006002c077806b00ee138437381150ede14b4133904905c6074c788906907b23f4c07a862b029b25cc9198620822b002c373806b20a2074c08a8f11213a0f640f341158ea61de49588de1213903be001806b001602240fd84e10eb24ac44f789f1139648cc0778113001607ec2709313011209a40fd865500ee13840058815022a1dd4525885f14e60f243108fce822b13142d140ef82261d6403592b113de272c0778805262503be03592b113e248cc4f7930900ee03bc078c93f04cd03be3ba877920aa42a40e986e70c5219c2054c6290dce283a006c75512dd000e0fd818d029a0f440788233001620543988115011201dc27086ff04d241e43ab878114a2293c906896d0996322478580470b461dd4421898310be0b8c1d183c91faa019c07780a90006003494181850aa2155c0d790731ef60b5c10080e68dff1df418f8a908c7f02d41534233801602240fd877b0a3e2054398811500ee1384147904f07f609a47ec826721260b8c3ab8a4112ea1e020c6c08900ee1bfc0c690710ede079c37f81fb031a08cc044907100ee14b432a8a3a8467022437f80f1001607ec373818d20e21dbc03b885f04ce1194296905d022a08cc239904b061e084a119c07709c2002c0f381ad03ae0f3c7bd85ed008619cc4c88a2b0aa215642ab89931e1641cc11981f701ca0b1431f47d791c610b237fc1fb0112002c07881150efa20540c6831f00ee1384548826920f21d5c00586552072170c1098a0713960f2452f8a5310be098c3c0877505c61bfc3eb907495033ddc5208a8d1fa1290603380f487a30f44838853520dd0f4628f8521211508be10083d081e3022403b822f01e240da506c755100a170c4b7ca071396297c52987d70dfe1e02472c38b0e0347fc3c0422f811201dc52585a3031b022403b80f18ef6487413340898016022451980f11e9e07ec044822f1eb63d4429a818c8dfb1184244422f801607ec27080f11e9e02247a8822f1eae1bf43738f588dfb205440b8f5d1eca232c13a8f52845f3d44290818d84f23d72078c22f00d6002c380808903f61384089818d2036239481385350a5a409480f86e712de170c5048a07241a25b494392b109921bf43158fcd00ea409403580f100062a2c2f68a8d1ee525be00590250dce131440b9031119622c480e902f03a618a45168ca691cb01ac2708759102a4ac44f792871396293c2e186e7204a14ac540901e831b002c0448113045e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac025806922e1061e17491bb001a154c7e49019030e469403c85210b0a029c0509191006a012c02390a31e921cec2f48614830f154c7e483a1236e06d4096800d0ece18ac0c342e9874246dc00685531f921d6c13e827322e2428c246804b237e17bc17491a50aae406416bc1b505ae18ac310c94713e1155e03a81dd01390ba603c80a10a2a146c17443a1801a154c7e483a10a56147c2988535232246948d991bb00861fdc4f6920d250632242a88f490c42155c97b4621859209cc85144cf809609321d0c0a9014e077c109400d89c2133c9a99171001a01a613790a2801b154c7e483a12322010c24784e1099e4d4c8b880a91ed601a411b804b01424c3c03c9019234a04b41d384e7001a46ec4c087431282094405582c91e910e8627083a12366133c9a9917104ae154c7e480a91ed6188485182cf0e9e15dc54492951e9240641f0925b074e04140fc8bb48c43138426793530c2b09bc8b844cf89c246dc26791bb09e213f48d291910c1f01e499044cfa36e0e848d984e101523dac03482370aa63f2441b84cf232213942f691a500f21db4050878d0096011c39f90a31e9246fc30e83750156170c80c826b073a04145fa45c38086123c0968a372709133e1d091b3106e13840548f6b00d208dc2a98fc9009a1d042c280270f1a01e403a8f490ea6469480c80ab007e1244096862b129627d426743a189c202a42d383a1236e140c27b91bb23221d049738a0127010e86270825701523dac2e191bb119247041d080a722e2077c80c83e1022611dc1d3926117fd170e27084ed09f246948c88079009a028c2abc1e90aad154e02485532032162e03a81d70139155e13e91708aa702a416dc17d042502a603982db232201342c280a1013a46ec270852b0a4e14542a991b7236646940548fc903ae4064315883505ad02a603982db232216148dd80a91e9201340508515234a149c8d9852b236e155c80c86510c5604f408f86e703f230e45438bbe8aaf04f403982db232216148dd80a91e9201340508527236614ac8db809d03ba45c4307811f0dce07e4851874f04a20b1c10292c717810b6e03985c309c20b6c8b8861521fa188404e81e303d207747e491b72032155c4f6858b13ce483c50c8f49015246ec29091a50ece0b5a2c5c2db22e201cc310809d03c63f240f491b70bda010c2e184e107162a2c8dd873b0b16428a2abc2db22e201cc310809d03ba40640f491b703c63f242e184e1241a25e42ab8a191e91188630a90fd0b86138401a804b0092428c7e4873b04e646ec29a8521236e46942f6923b1515185616d917100e60c0413183c9078a085216dc5c309c201cc30790a30096162c8dd80a90aa609f47a490fd05b60c04387877b04c6094412991a506c20b1c15e842d07aa117480c835900de1734958930b2365162e039804b013a170c270849f0a6a14842998743236e46948d9825104a60b241b68f49046615642c58fc903ae4064328811f0c5630aa2c5c041035a17b4117858b13cd170e03980a7014200d40258049008e428c7e48f490e76170c2f491710c1f0a2413791bb05fa43f22f4c1e904d646dc80c85ed1432484454545c380e6028402590a3014e170c8dd82fd21fa09bc8b881e9236e0bee27b84e505f5170e14484fd22e207a48db42fb85f646ca2c5d20f03f2054a2c2c04d0a5a02822abc0430bda129c54585510e764c3416490a28aa71d4c3ad82db21f911ce3078176815302cc02380730152027485182c925ea038c06f831382c211143698208815301cc023809d051209cc8b890fd03ba0c0405442fb8b2a4692174d1b3236e4644139827d214645c402590651f92078c04e42338b0a1abc2c5422f808617a20fdc3130eea48aa0c2c313149102a6131808988ce0852006c12d03660612001c00b03f613840448077000602a41748f570a3e148428a877b1eb63d747aa873104663d3423993ad04ce0b8c5428a330dce292c17d8f610c4e1d5440281ed0f0200342de8a550aa2155c9198f5f0c420b4431680e5045e3d8a239c077013a011c54242338a2a3d542908f5d0a3e3d6c27084730dce08ca239c5211eba147c1fd8f530a2a3d5439880771eb6138404e8765006a011c0248f631dea4ca47a587570ab248342f681cd14a226442dd878085d302a4044800b098a168c8428a3285af01bc3ec41c190c61ca2054c003011207ec27082d71eae02a41748f4d00de11cc7ad862b038209a47b189fd13e24c142d180770eea217c1d1878f27423d2a0e0c00305ae3d5c1748f4d08e63d6c31581fb011202a47a981c10b463d4c03b8775210a099c7a88311051e3d743c58c61195111ce00581fb0112000c16b8f5701520ba47a6806f00ee138429a852b1eba3d542398f5304d23d8c317908714163bd2239c00303f6022416b85a30a6a3d74842928e87a321149978889139a279a174c0a900060b5c7ab808900ee07ec00582e91eb614d47ae83d105ae168a174c3d91ec61d8c03b84e10c520ba47ae876f0a5a0c3c42f8f551ea60e8c0e98dc113c90ba61ec8f630c521b9c3b1807705d20f463ba908510be3d441e4828f1ea50ba67b088051bfa4a22054c1fb000602a434b8f5a8153000c0548f4d05ae3d5c00586550dce18ac50740a980060b5c7ab80890016077c1ec8f5b01523d8a16bc3d1011201dc3bd800303f6) (ReplayFast.packedGroup 6 0x3477580370e86094415480cd0aa209ac8c88559236614643c68837227209dc87e8085029509ae2898474846b00347758037060a46ec11a826b227246cc17e811b21fa09c4031827b2146025c8b8874312be094c919838d071e3f248df88cf119646dc8e086e5264d0c1603f800d1dd609fc14890fd22720c04172c77b04cd079e0068eeb03ce46cc0348f6b04d646ec13f829305220a2c87e91712272428c03e830104c6099c1e083c50e1e0b4e129825107120abe15e842c84d70034775823522720bf487e827104f6428c8b8874304a6094416382bd070210b4182847b247908d60068eeb04ee0a0c87e90a300fa052a034c037020601a20f3c75f00ca00dc08d806780ce4ac2034c05f00d101b60068eeb00da428c13890fd050644e414591bb050e45c418782fd0425048600681b71dd501b60068eeb029a45c403690fd04fe09dc090414d801a3bac1468293024344e48dd82c905f501b60068eeb00da048489c829123761d0c3b7825304a20e04161842d078a11ac132412180da0b2412892f50e1e1c441c08af7246e008413282a7078a10b2034c7d500cf4a5c04b400d801a44e4034826b22e207a40338047024214d48dd8279184e43f2036c38900d90486033804700d209ac8b881e9001a44e4051807721fa09e446791ba80cf019c8d9806904d645c40f48531014d019e034826b22e207a4033852b014d019e00691391e92048416990192322123c020855903ce05347b580ab00ce08d403c8077234a43f427182e4846b0b4c80c8f4900d209ac8b881e9001a44e432480a31f92012c09690a3046a0abc49e896501990536034826b22e207a41699019001a01cc32480a31f92012c0d7814d2145079e034800d2272138428f8535234a46ec037881503cd0b4e7a48069001a44e4544919105a613842988535236646ec0908559191220541c142d380d2003489c930f00960b4c851426b801a44e4135827521f90c2646191be84d7003489c826b001a44e4184828121450e861b0846507bd0b7622182dc8613012c03b814a85f71d0c128414d8b4e464412091391e9207f411982af0ab2317a034c14d00d10b6e2f68a8a829b01d4006913905a6428c025855722e20a3c13a814c85a70a141368281237643f4187917084d70a3c8dd406d85a60932034c06905b64062034c0691e92011c80c91b7001a44e403980a1013a138417d90fd00da0c248d2862b0ece13344f689f3241a295c13a917103c63f24136826b214646ec246852d237e497c8c84309801a44e4290827923750bee03980691e92011c04e80a1016646dc0069139047606148de82fb234a126428a85210a361dec9d68033232246ec8d9883d04ce11941b3880707be078c7e4813b024e17b42ef8c3485f701cc0c291bd00d23d2402380a109c202cc80c91b7001a01bc315875f099a27b44f9920d14ae09ac8dd852d02961dbc8c890a304ce1cec022928b0612154407192bf08920b620cfc597236501a68db80691ed6067c03980bd001a44e4050804d0096464485181fd055e0bec08e8bce833f01a47b58073017a003489c819f0742469428a85210a3646448dd91b3046620542ac8c2f107a09e40c290fc874346dc80c80691ed6067c27084c500de18ac32883a123761d64135933309990e8605e852d0a6646448d982330ab230aa135c073001a44e41478279050a45c487e90a3030a12348de91bf100e378a0cfc00d023a44e20a6d1bb21fa052e3b7874310be099c12989d104a104263a7825281530c8c5cb406981d6084a00ac9d311f100360548f6b0aa63f2400690fd00ee0054270806904d6028405391910096011c8518f49046a02ac08491b709ca46949d68a35033e101c80c917100ce0dc42e1410981523dac00a84e1001a43f403b80690142011c7a480ab0096428c11a826b2322123c05381ad006a154c7e4935303be45c480c837103f2019c096814a80d30054270800d21fa01dc05491b300d217a48db4069802a003487e80770a0613dc8dd85852321005600690fd210a46f403b80a91ed600548d2806b0faa27b44f7920d2612272c0348f4901560e848d9810901e60b8c92a826723761c3c4028c890b8246442a8804d08ea14ac0a691b68743003487e807701520e848db85310bd3029c0ef92848743003487e807704d646442a98fc900d23d2401f80a91ed642148de8015234a1f544f6920d0bda299c54591bb0e561dbc29982e9906e1e32135c04d0a4e0282034c0a91ed6003487e9085237a00548d287d513da483403b85531f92011c05080690a6614c429391bb236e0e2c8c841878e9e09420a6c113262501a600a80a9001a053487e4015801a43f484291bd00ee154c7e480151e92011c05085150a3e148428d9191236e46ec8d98755100a1cc44724015801a43f49d683a300ee154c7e480a91ed602ac01f80690a3628d405080a70c46013402581ad033e46448519019091e08d4033812d002a0622034c0a92366003487e807700d21b9c8db851f146a190410940698aa63f240fc80a91ed646cc084800d21fa00fc05580bd00ee25ac2a885592322013428a84bd146a496c4a18cf2801b0e848db800d0aa63f2417491bb030e01d42c29191008617b403485330a4246cc8d287f713da483454584a70e561cec2ac90a31e92012c0dac2c904a101a60c380750142)) (q (ReplayFast.packedGroup 6 0x3cc02a90a283cf0034775803d119e23148db932f237d0466263899f056d03ce034803b21fa0034775827104f609fc8519171023246ea034c03b21fa0034775806904f645c2034cfc900d203cc8dd410d8e9e0b32079c03b21fa003413f8eea80d300ec87e800d1dd601a413890a280d3019c3b4800d1dd600e47b5805f0e8601a489c80cd1196233c46291c1236e46fc0e585ef021a025c4ad895f241a48cc997867323221b9407991b2821b00340858eea80d300ec87e800d04ee3baa01dc00d1dd63dac02f8069227204340f3830923760e048b8803b061e231480c91bf06063f240d882832146130c27088cf012e46dc4ad895f0bde4834919866f265e18ac1854303861246ec1c0917100d244e40068eeb06060e0e02a8118870300347758069051a44e2188c84d06d50c2e8c8851323490c260068eeb00d20a4489c430580aa1d341ca825285ff287431842fd80a612f2169c74f00b212fa0f3c7fb001a3bac7b580692272019c16991bb105246cc17e917103ce0bfc181c28321450bfe033877510be0f041338311061610b43a183890896093a0f3c2fd22e20c3c80c803b001a3bac086805f002e02148d284ef0506428c0f387430232094c04b8fc906da0e3c4ad895d025a46fc4bc89cb02a217042f385f10aa212fc8c842fd801a0a3477542d3801a0a4477542af854e10b2034c0670eea3dac0068eeb0606099c1328021002e01a441591bb05260a2c8b890a3078a0f04088842d057a05363cd82a680d3019c181877504ca003477580690e221fe42348907029a46ec3a190a3050e0bfc8b8414d80ce0c0c3ba8267002e09940068eeb05260a2c8b890a30782120408882af06a501a603383030eea099c0408085002e09940068eeb00d246ec149828b22e2428c1e283c105a501a68d29019001a3bac02f806905fe45c414381bd214605347a480370156040c04b90e312b101a60068eeb09c213a4034878c85d31acc16ec13309510b6e320851114690b3602c936a84d7163411ac63b0d6508be3068642804f1d0429280268297015c7be402780a6009a090c5990d6500ee0068eeb006a00ec01c90a31f9204663a1838d04a503ce41b85250f1903262a4879c81170d841ef406d825e0852034c7412321019e8de800d1dd601b400b803500d246ec04580671e92014c028804f2322428c7e4827105060a1c39d90fd227245c43b782fd15ee0c3c7b5847d059a406402f8121019246cc087809712b6483454582db0be20c248db40c9906e0d6a045c017003600640068eeb011644e4079919109f6032441b91b281e70034775874124960334851828722e10326270800d1dd613a427f91a5236e1db4467878d22e21d0c14390a281170034775828d050645c485180592322233c27f91b680cf01a48dd8035002e00347758067227209dc1468283023243f48b890a30ede0c3c02c805510be40648c88fc9074601840d8812d012e25644ae84cb13960624311808b236649448d2862b0469022e0068eeb023220242ac85c080cf01a48dd8035002e0034775808b21fa09c413d90a322e2016402a91911f9203cc04590fd019246943b0800d1dd6018c46791b70396019a079c00d022e3baa064c00d1dd6032408d8103236616547b540c981e6003477580630192025a079c00d1dd606c40e59019098246da064c95b12b248344b680c91ed616548d98559045e08d2064c00d1dd6018c05582ef01e5022e0068eeb05fa49547b582e300be02ac081932b234a022c04b934d12b1022e0068eeb07020034775830f098245c40ea91b680d300d400b800d1dd609fc3aa829305220a2c87e91712272428c02c805500a246447e48f490a02022c8d2806500d240641e4826305c60c047b580ab02064caa034c00d1dd601940d8812d00d23dac1808263074625c2045c731001a3bac280828b21460a4489c829322e209fc87e830507f61dec7b5901915ee017c08181b1058e0e2404b824f12b61d349068b01237d01b68de800d1dd601b47a480c90116428c0a591bb04fe0a4c14884f521fa45c489c826b2349052e04590a309c20034775874304a6094416e9171051a09ec89c90fd0296130c04282e885bb003477580cd22720b7413b90fd0ede100413240cd819a08d2174c837234a13bc8d940cd89c2003477584f30a0a46948d9876d05d1022e0068eeb0116025404984e11e920a2c1388283050e46ec87e913922e208ec3b782fd061e3dac80c80ab019a469424c8085275a2bdc1338a2f07461094171862301e625cc98288cf0312193c09586b1247103360068eeb09e608d2064c00d1dd6033406491bb03ce428c138828721fa45c41878381836e40620f3c00d1dd61d0c12981e720320e0c87e827b070245c21c1c08102950e060068eeb071a3f240e58235919e46da0f3c00d1dd606f40d89171071a3f22064c00d1dd6033404781ad006e09fc1498291051643f48b891392146079c0118085010201f48d290191ed606c405587d51f9227b41c68967049a05c415481f70191079e0888af70e1e094c1288381057a48dc21683c504c503360068eeb006e079c8d282351ed6017c081809712b625644b3896d019a46ec13f829305220a2c87e91712272428c135c0850ef62bdc088c2c707120932066c00d1dd6040c055805f019a428c13890fd010a044492a40cd8eda) (q (ReplayFast.packedGroup 6 0x1b6c2e051718a8e171c2d0513988d6040410c50fd912e0f7a871c7eb124203a2854c1a924311bce36285c70de50ebe8e688fd11f21a941d784c6a14724cc90950a18cae47aa84fc4550f9a0cc437f509d88de241a84dc19708ce0f6a84cc87111d5425e22084611b8142563f480e8a11b1fcc44989028b0f151c2e38586a1131f1493650878fde1ca2534c5c914ed15ee4498a688adb11bc07489070fc629a220bc05105aa09521dec56d0af61aca1ddc3bd082e0eea842c131062103d602b80f4a1070c0c290874125264b9c3658547249141fe03a812f03ae06aa838d20d20e141f63e58882a0f717149785075a0ea2e6c0a18bb2a0eb051c0a28b94a0e31cc494549018f26240441087f8a0df15d4167506780a2419a835c5190b410b2e02a82caa0d3016416549c7a486271a833c74905aa0942580c40710bd0b2e1658b00831b1d2c0c642e5810a0b92832c73d0f193f7e3a3804d0a4e3f7a831c92f0911414e48c88eca09b218c476503990c621520c6c5230319408e8119031179a0c9c60c503186460cc45ec5023978e2fac19e8be09e170154785460b8e8e408a0c6c60b07c5041e0558107031940a602b92eea04715d4411501980ca13327f0c79325453f7e2ba84749fbb045c04b4fdb8eea49f27ecc06103624dd27ebc29911ba0adc08c899f239a26ac47f83af05e51ede366844724f11886314862126911eae3d587b70e513f563a387450c2d3f4e495844d0daa3d4c47788631ef93f462e684d102024aca3ccc7990d653f368fe804f1bf53f26112822b17293e260d181a700653e0e36c88dd03e61aec4b14f0b872a3c2a7c0c2a306313df63da87a90e5121ae435887b0e513dae23381a904293d9636b86d91b6d3d8e8fe86d5089a082402784bf25821ed44784f6188ce065c1084f5f8332084a63bc1990429105623381a504210aee22686d50f7617242a388f118ee160215ac2bb082a0ad2046c08d0b493d762e493809eb32c2c1118ab89eaf461476584e9232d208e41193609eab1b3c496886f1ea711344764f4f8bb2196c2fb4a418daa29026fdc6d51bf53d3644b92f89cd310c41918e689e971b54226892b11d93d2636a844d125623ba785c74d04a93bfe36a91e2863722544834317863610a418b4ef583261a143274eeb82c6496a734c299056d37fe54d88fa9bfb1b1c48e86f89bf711341044df9889a47f42bc926c93fb1b1c4fe4de38ef2099209dc5e30275378622f83549b83103c6b7c92f090d256649484410d8e25644764d49888223ba384c6c708821c2241ac935106932a6356864e881310ec204848698c301f41314c5f864e0a643d180c7056d313e231891f090d30862a780ba979f16bc37f4b018e92094257bc71b26792a5e14c81189523213c2544a8f864e1f62542d2c311fd2a06205848694e702041314a6f886a0d7c1f4824306ee28b415d4a6d8e92093a20fc9bf083d299e492921a8d47159435186ec94bf1f3447c4a57934e471c0ff4a5588be0d342444a4d857628b41bf4a4990de23b2521c299064e0ada520c44d11dd28ee36489fc946f151c2c04a19886228644ec84790832105c15b837b145b26d44d14a19944626cc50c4a2b889a471250fc8b50ca1286615b841d06f5283e4968a0d90e223b23dcc25d25b91eb63dc87ad0e51281e22a88fa94030fcc94649f38d9227ca4fec93725fd27ce49686f693df103c49f472d92721cb231ac4030c69192637f881b0d46192453649e7925e10f44a0884293cb0d3c9c3496b889625aa4e8c3f3068611e24e1c7cd11f926561b0839a93271d1c9b5499193860ee24c1c44b125a1b1c47649818d2a25e6496883492eb1b2437b4973923a1bda4b5c6c712d525c63ba826492df177c09d496d84e242da4b5c9310e692596207848292b3118c24388af120d252e2078486928f118c21e891f091225068fe86d505a223ba49fc92f0915170e21e83490b8524f62ed864c91cb135c39448e384b20eda470c34f109b24e4421c40f091520f649d8695106b1b1c37b48178d8e181a40ac67f0ded203e33f86f4900f05a41cd47d98f9a1bfa3ebc4a9033d1e3e34a86f68ecb1b1c37c475785f21d3e4d789c08e6b1ef4477472f92721222396c40b09151cae2318711924a1222384c93b11dd1bfe53788fc8dcb24ec2444649939e159231fc9af05e517a646e888106be17a2313c45d080a121a30ac16f0411130e06384c28c0f19f437b45e993a623fa2e1c45f0911170644088fa8aaf0dd415c4553927611f22a4c35f098d130e250849908e6158a24cc4350d7a031c246c14703fd11f634386c30ded11ee12b831488e727ac4c64403943e2a7a1e2c74d049d0f0622e83fd23950e3e02a824c871b1d0c12743898d9248221c1c24f049a1c3c00b826687031b24105430b88ba100c24343098e86012c12843038a423082166c74126a907ee09781db009e11ca0f3c6ad0c0e184a0cfc04f02f2080c359418580f64742088c13106d503ce03e81fa80d30bdc4d7894c80cf20a43c6403b8be24bf2006c03b00ce003477580cd21fa09c403490a2819b01f40c24069801a3bac13d827f04ee45c48dd91390e86033446288cb00d204444754069918a46fc1c18fc9119e46dc2f7800d1dd6072c46591c10076019c02c919103ce279c91986730dca067a01dc00d1dd600ec87e806904e2) (ReplayFast.packedGroup 6 0x4f6e015801d01c1476643891d8941b111c50653d99a3a030467553d788be0d3485153d5888e102c6b753d388be25029a1d3cd2686038a74cc5a509a2175a408ce991d1a204474853d1802e05ca8ecc44724be23c2128d1d904a14f3e1cd805507314f36010801701c54f2e92f88eaa793111c43e86cd11e14cce9998d8307e2324a9e3c6611b654dee2689338a43304049bd47b9a432347419f8db8834b06943dc4251872e1d3412853c5910223fa3fac7f10fea1ca29e1c1a5034200ca42fc77510bd414e223887120a54f063659248a71f1b443dd8a68829b4e3c7a940b9817205329c6c6d514824e343c980e8a77f1b4493687af27194b4606092d0a77b178c359531789364c5a92ac0c50f46472e35e86488627185422286d30626277c8189255239523962d085a30a9a23920d4c46703514eee36d88810b82196c2ec817f0c691d361cb874d07354ece04181aa924f151c2e485a10fbe249a904c3612411490e92193b31a814ee64388f52a76f04f46fd525f87321d2492f53b5856e04644d386a913aa15929d8c6d127614ece19783251a394ec63dd88f0875f116c4d583ae85db115c8e689bb05da131a3f4c4630fd14ebe06093a985320aca9d2c9251e99473e33b91cea74729dc2c092e380a64b8a9cec6970f16236a9cdc933090d4e6622d82f78f9a0bda9cbc6cb0b014e5622b845b1b354e4e23091f885130a2485b53118b9a4c429c8ce731cc20a2473e49278b9216843f287290f561d2c2c047e9924e1fa29c7c3911bf519262d9833308b61f34324538586820d146dc4195832a084a4b6d385207a25b47485385a70a09fc145901aa71b4274074877102f54e2643880aca6a7360c9a98c92a70f0d041958d40a1833a648608271208d4e1673182731ce144de2308486a22b110c43d87c111d53a4e132897100ee1dbc7499115052644da16ac2d507314e0e0108262a6ff34143e68cc8a0d741ac2d2537d81a202ea9bdc7ed062d4de6146829104ee432a9bbc2751ce94dd69558212a6e71e0c46c48678bc2223c4339278a6bb1eb49ae53718a8e4d529b7c19926db1a14328536989ce3aea9b3c21500f6085a9b2c44302d6035c1025361813a282c0248204a6bf47342e0535ba55608429acc6af0b494d5e2a385a4874b013c0fe4015874a00529aac4d10b394d4e12c83f121594d3e023809ea10f2a642e042eba11a421c484401588ae0ea4175801480fb065c03e909aa6170854985821680fb0f7c3bc826700fa08429a6c361112e0f729a5c68503dd4d1603a81aa877726fc1dd47578eae238a9a1c01b03554cfe36d89c2a44f0d2c14e846b244d47ae32d91ea835322740d483dea67b05f410a52118d9e484299ac97126690236040808ca677005c13153399526193299bcde305c2098c0408650a66b0b8463085a286c70d8c0d5533387f20fb4642436386c604bc1cb53318b9a029a996c8711e954cae35288faa44f1fb49135329888e4c9e49592f8a63b10cc2188cbaa633109c1b19317a556085a47cc7bd12564262176c2ed11f14c563bb872882d321dc0b4839ca6271dc445353118f1614fa985c18f25554c263cf82b68adb03a43ee856c854b0a94445524ba4961932983c4d10a7105ee24d817aa60b1b4467b52fd88520b7a3f4c7e912114be63dd926ca5ef01cc03d81eaa5df078410a52e78b5a054e2508562829f054c002814ea5bb1fb496e52df8d5a1ac42c452dd82023d72963c23f24b54b060cc913890eb0a8421642498886092443a8398875f0ebc17940af832a02ba959c073014125be0c7896ea55703f496f529f937626ac12c83ed253d0bb620e82ed076d47961b191e48fff0bc420e83be81f703ec3ff52a3848e05941ce52a1934a263294fc8e3083a0bc294ec845138d4a6e0408266a52f056c0b58032a52b065c89c522b8d9648aa3f3c6810fcd4a3e19783471aa54a1612c83ed21594a0e215842507314a0610a91f1035549f634b88daa4f30d9442a49c7938e00ea92fc39907360154128525d970e2e2c394525b86c600ca450c8a5114149560ad8032a4971ac42ce524580a61502921c32f0676343a028c05105f548fe03e80a4a47b01f442f52398416082402792d2a12b248484a51dda3ba0e7a91bc053097d48b601481aa80ef01dc131522b895a1602153c0b9054d48661a3833b1a55242e237890a933321849558998a42305bc10648a191421ca28d2c6cf23494826233842c836b01440da4615888a18528ffc1690c3947ee394889b23eb097c1ee51dd88560b7a44dc89111361ca28e8c7df0fca1ca28e5c44504111f9e26886508fc31f843f38728951f116c54741e78d62079a84fc911213d298e2998a62a38301ac99550a189fa4ce2818c0192535270e22d89c29f931b5c8504ef5865e40c26e0c5e31de925062208dc091cf08b47e448df88962502423c13511cd07d646f8846816307d40584a65851229922e0c4590b81426622390988b0f1b142c349018ee22402627c441189d0b363b682cc808713fc9ac403b808600ea30ac6cf0c2946fe363897285b7020c16d51bd88c2085a842c43f2389105e3a48416870f0e1c84240f58e9603d20c3c059030d3d4e36a8f52a37714b49734a35810a28d2443c059110d46de2308c76a367082c7e680e2a34b082410580b3244146460b6820ca30b05a443e839a8b83)))) (q (q (ReplayFast.packedGroup 6 0x6545988b7123962de240cd1fd01a237ec0aa8fcd170e2e2c0ca42f7858a47f40d08dfb02aa04f4520879f1ea61d1442b8eff1f9a1b540cd92d10f720bdc90e8357103129ae50c836f0231206648880bd0f3e1a7c24d8819227e1f346878d3527f2286240cc7930f8e1fe42bc871f0ee64aac97842f7a3fa02f46fd8155027a215c77f8fcd089a2e1c5c58d2b05ee354c26ed45108d650b41c38211085a0a8c05742f79af210bc73489a3136a1a7c6cc932b23d90b1690e819b0442341416292d1150a06849bf8cc90442112c8448cf70b661a7c66f8347149233f435e82f721321e7c40d864914d604144d58fd685ef1154a0c8cd307ce0d7c23c89d713b647341768953278a21fc40d8d030f3e1a1447786ad26010b1690e819b263a088465d8d05068e4b4454281a111ba4dfc66482990d3e337c1d789d7251a0f9c66987b7088e21c467e88ed24aa4c120d0c19b044e4b449378cab1ea629048fe834712221d143cf80bd243a511c0d09089288a16cc324869b213d068665587cd017a1e7c488845518c60d5c2188a43053244fc4cf87930ff226ac3e3877305ee15e407592f08337068440c8a4123fa0b142258f531bf6066c1c3842d08d64b445af81a1103229043d88f530e8a2d6c36a904d0e5247f46fd819b1d263bfc6b28d8306be03447e68155006636e46a087cd015e356c1308db309ba22649b6426188b222049e292c311c5066e0d0881923fa03449688b5b16be3f346fd8e9302aa00cc52087b11ea61d1436a819b080e413444d872904c20f82749d2d11b72068440c8a4123fa0b142258f531bf62d7c5ad80d1222a0e1c216846b1a821f3494788df10e23a4a88acfcd08ce4f0c10a4819a43a4b446dc81a124de33ac6a0928f0f9a112c8448da701861a7c6c184590b662d6c5af8a491b5e510c2468d65222a1034438909911da1e7c3d886ad10324f146d981990d0a219c32693150c9d206654c8a9d139e254c2b1881909421df493e8d9e891b10dc246544388b2261c8e689ab278a36cc7af80eb1faf096417a41a1a5a236e468e8fd7089a513c8fe80bd0f7237ec09e81a11b06510c77f8a6f1ac9510e9688db90f7234747eb8f53089a513c6fd813d23fa02f40d08d832892116442b944310e235920d0c69f034151466fd8155285a3d820d0c1a11fad4f6690e83568343119c7a9844d149221c4a0e81a104293f5e90e8fd6891b1afc2464fd7a5a23474675843903e64f6493787b91b7235049f6869f1b063f5ca27842118ee36cc22394411ac93f5e14c87cd1fae290c36d899f1b6626ac7af80eb05ed513e3cf87a324da369a968d09725a1510e21a835f11ba1f3414c8a432886267c4d186a5239a26ac4da88ff05e60ea41bd544385320d7c21a8069020a0462968d451286e51442e192d1289e50f422d833328861014a274a4d84862932a29c3552845514690e844108c20d5424452d1a5a2103ca27c441226d4b462208cab08c2086c24384891a0a0f940a6831f1ea6290446f8dfb23fa35e442b879f1a5604f405e92d1149b10d4526544d81d63d82a25c9dd0b81512690e94479a82089c63654459b4e089c650544388c20f94a1d943d0f9a09643a7835f081650fa3a7c215042e05f407583b50e9e0bd28e9d1d305e9510614c93eaa87f31ec10d8cd2a87b332410d8c6ca877337c10d8c84a873067403981eea3231b3c22480d72321252e230894aa86f237ca11543588c208529a9c2731d953a4e6a084111d264d4aa19c4592789502621e8626a7ef0504a0452d1848634aa20cc243208e106412793f725a137866f08486a1370f1453688ea890b11742424301a1360c047b052158882117490a543188822922a17c42f06f550b67e680faa7f334d41f38d3aa6574fe46bc42eda39a237499582ec9f0347f47e691b325a63e02a15c88f0bc2192aa14ce8f1d2213c47455427911e22643d64195a55606540194f4f828a3d3aa12c299086a2512a11c43f0df950862988a7a9d333a642d0541f803200a40bb541d9bf63f340bb541ba3e61b4c4ef854723e24c5a844c44b21115066217843319a54136225904ca82f112c2165415923229221dcc3eb0771152622b8548a827214c2f1836aa8230da41ee540f86be0de2542cceb122234121dfc459150a0efa070c02900360382a06c3eb06ed4f1636d93c4a81721bc0565409828a33f244ec685113a2362947d28f066636e290ac92f090b1014242520788c24852524c6cd14912596230896481b71b442a386b3093602b43e285df0c06036c903535b808e038206dc0db01aa4f0c9ad540782fe4b12a02c6772645500e3dd88e8a80322044c453ff90de473a9fed3f70af54fee1de8616a7ef1b449fb53f987ce36629f3c86f27cd0c1e074830714714fde3df886d11d10706368926d11da1ebc3df81c0a7eb1b443dd854727450c36437830ca7e721bc47453f192323d329f7c421042d4fb6229845b1b750c3634788da81730c3405c447b8f9211ea9f5c4570f9a1b6c2f453e9883a0dbc15952c588b2220496285c084a71d0c12944199e5e4bd482342f98096094a17ac2f908320bd29d7c243275d444e889880b22214f9e34788d4a7cb1dac453410980b204229f1c98b136a0dda9f0c73d11b54f7e1a6845f0909356e9ef8d5b07e6360a9efc3e907da35929eec01b0046027286ac3e921a9) (ReplayFast.packedGroup 6 0x2ef45558aaf0d6a1dcc20c8bc30b6a2ee42568a370f7e1ebc39485dd0d6510662a387bb0fbe28dc2b484b727624744211841925794d363d780c890f31efc43c88f093a7237414c89d313854486890850109ea446a4b7c4012699075e22581d68fe310fc89b415982b225ba152c7f1054917a622c85e8a58f111494b92c7073d34de22c8d36a1db0a1413690eca78b190484553bf8732052c1cb53a38d2e1a1425d4169881a05a29c8ce8d04e242ca9c6c259217d4dde9bb90c304ee3a6a9bbc28d26ed4e1674490af04f644229aec74b097d422e04184ba8aff15fc845428b851609c48765121a24213a48924a4d949a12f2150c72905424d72947d18b1d664a3c76b4e919d223a242738e8aa6ff1c3c25d53798d621abc30d532ba43a0d4298ec44711e1105621384210731099e4b8841504cd4c56014801b01c54c160998172a5a309b41418e7885b308e416c52c38daa23c2678c5b10b6e33c2908c44524214a4635d86b9177549ae10f8aae9d9b4a5c104428f851e3b328c5d26b231613a48cf42d9847a0b62947c4e71d7949ae27a850122f9496e35c86b71b4548de91b8cb5065e32c291bc33b064a330a917c6b90d6e30a2916c2cf07c6190c3a5839ca3db1b5491c51dd8da24e8a8e5c22317fd3ffe6778dab0186306a793cf27191e197c6d64f278cca195c6484f0b9ffe45bc1d990c89c4f1aec35c86b719e9293602c8f0a824f2934793811f024e389a73ed03b216a09c4747428fa6f239f413c828f1ce539f69bc8e7d04ea3a8a2c0c6d10b01186630c8e7b04da39aa30cc28304ee40921cac2cf0c320e5430b51aba356303c1118ce2a35708b41128bb8a32b242c23783c704294456221839a9d9346548d584f51d91444e931859ca1e71d1c1f1508b8e8e48da82ac04b256541465ff822319ad3f5e7eb905520a209cc1459390a0ab3f5c149827d27214146732827f20393f5e7eb905104de0a1c9c85051a19609c47514fd7a0a2409c13d8e6c82af05940ab92aa9e6b3cd47eb8273051639ea7ebce6b04fe409279ad08b1dae09c487948e78dba239c9378bb7043e2e7a785c44300a6015c8ee442b885610941cf4ecd9d9a42b485b82931ce13b367668e9104fa3a1a766c27f04f64442749c4bb0e3612a2714c5b119c935561928d3e865735541954e03a3e6496c216432b8656342c19b8be09aab0d046aa4dd9a16a0e9c7fa48e388ae238a6bdc6b10b4935561948335178d354e8878e8703963e72696c6d70c610086010922c86570cac1908bcc82f3008c00b817886ff11bc1bf49a1948626844e14d2b8d9a49ac47488ef0ad210843f9890897231b349f941c1a11a07043d7926a9717415447a9058838307049fe8421120d1d3e3a7921b029a30fc5f4832d17f2118c483887f24e21f247a68c0907d20d7c22b825911c627044d782f305ea0a5c14c80eb17ae10f40cd82188467061c53692f504652e1e347921f03e12de626b86528e9f05345fc874f07d20fdc604869f17511d3e5bc921d029a30fc6208bf9091611845f4832d0f9a116c2028c0906be1d3a5bcc14d18822de490e814d17f230241af8459063e118461f8be90f9a1d3e12c874e96f34874a0483548497092ca114b1d86be5092542c2431ac928b697a838f04091e26516837683370684216414d829a066c3abc46f089a47cc9c643d381ae057c10243a588de3d3418d81aa83430f4c0d0430790163b32125d09d087e44dc2378215079a4d9c51c80e9034210b405c82bf040a0c6c926419b829a066c3ab926f102225341839385213a223434f80e9147203cc3b8846f042a4c2c175824b150a25b445c88b70f1241941d281f0950b092c3dc81df008e07f43a293e0949b3c9c715811d1d19286650c811f024a38a2183c757029a0c1c1ac4a199e6a045c74f494d963a08845ad4811964208845af475783360534231843d090e170c244831f07ca1014207840b287e50eca1e835f08ae096484e80e9147221fc3e480eb0ead1ee60ee821489bb4f749a2441989364a4217bc59b0b2e14da0ebc7c110da23aa0cdc19b029a137451c80e924de1a7c079846f042a427416287b903ae22e40ee840d12da4bd440841d78336053426e926f0d3e11bc07482c50f72075c17b844721320dfc3c9922e85ef0bdc40c8d5b14da0e34889841883af28e4074926f0d3e03cc237821505ee2534223887121320e741bf81d7103e25b24a6c8191ab6090c81948118b2e3c9c408481999a608846b244dd860e0d5a1bfd1f3277d066e0a6844108c6066c24441a1826a068217bcd1d044232ea162cdb9044234120d0c85106d5066e90d8354829b066c5c88b8d03423f346fd91fd029a03441628cad02aa0652162c227286e36ea0a6c1a11bf63f347a9844d03362e345c88dd91a5a0cfc0a68cad02aa0b1426e8dbb1a5a3bfc6bd84351bf63d4c78591fd017a04f4520879f10ae37646aa835727da0a6452189a3134a26d417b847706df090c1bf42f7886a28647018e01208e0dbc4a642c5833634b40d08dd9067e05346568eff1af647f405e8dfb027a29043cf844d061629bc6cd414da3fa02f46fd813d14821e7c7a98857089a089c6dd913707ca05345268d7a8343066c683821b044232b484b8dba8337066c0d082c5089a1b545208fcd1bf647f48e2879f02aa02f417b908901a22064488921d0936)) (q (ReplayFast.packedGroup 6 0x702695c01f1a554f0e00f93c2832b007c0ca40af803e02baa13c01f284d4dd600f9374a633007ca2847f5803e1fd2493c01f124d0c4e00f831291cb007c47251d1803e4742175c01f05d54c2e00f930aa56f007c98c52ab803e4aaa07dc01f01f515b600f856c9143007c45051a5803e46922bdc01f0af53f8600f8fe08f5b007c3d651fb803e47ea3f0c01f0fc1226e00f889a9f13007c7c4521f803e487a7e9c01f1fa53df600f8f7c8f57007c3d5486b803e21aa910c01f2441478600f92b68ad3007c2b44729803e1ca2019c01f00651d7e248875e822b18340ed8114a38301e434793a30e1e4a4a793d1e11916303c10d8ce29e23013425e4ef780ca13cc78847cb8f96352a587c13323e210841044abd803e3f347c440ab8156470215ac24305692abe7b68e41035e3952554cf271b5e36cc32d8c9293a310bc4e8449ba11222fc056401f89362c3c5548ef7003e2af41168aaea8b728544ff4b0f89362aa45878abd28b51c063988700a5df4bbc89b5469925e4222a33c92f286d1f66199845b0fb1517636a93eca4e31b644e1434988be0d2454a50cb88c24e9a5afc34f10852aa677b801f212e126c5544adf923e49c2554cb5f15522b7a530c92f21310a26423842c850b29841448281050a09b48654289a8ba09bc1444de19bc2122a4e9c45b13a551962318904a8c31e8c547539189da141c75752d180164b449c84e65a03a40cc13b8e64a8bb42b41399110a8b73bdc00f543fa65a50729d7c939274d49ae19b82431e09484e21e8964a3ff247c9094abd8446089455e50fda87e27d260ec92f0c4d2aa61118aa896bf08a49354b3f88de246418d45b78b6e16bc60e4b2189ea3ac2569c46f063500b63dd8a40803f2cfc5af801f16422b4c87e814d005a47f287ecb3f125e2d7a5bec871125e3d4a5bac8770d1e47fa418cf53106223c259fc49b28b92cce3de8f4896571eec7a44afd8daa11345208a57a5f2125a49fc44b0f7a23aa39ac44b0e691c567a484978f7a46ca12ac32d12d9007e00f840f28b505c649980318f7a352200fc92f003e20443a7401f927e0c7c00f8b3310222cfc21b8497069e4fe45698b2b16ea4ebc06086c114ad007e4978afd10222cfc0fb84970e2a00c400f85c309162cac12a840f02e2090c7ba833715a52bf61a6814d15a5204623093d4892f204457e813d092e2cfc0a09460892f43f4408813d092e2df2016c01f005a4fe449980e30f7a2902a31c8c3118e3a8a87ed3b7164121f6462861c8c3f11bc63b449d90e2111c1cd446986c211a487e4497892e127443e86cd0c3d51866fd8b20a8bf24bc0a64811827a425c6fd8810a8bb11c440850ffa1fe443a408c81115a5126e36a849aa8b7516c57e821b15a5516e111821f155151662308a8096fb2df40a18afc92df11a44b754318db250c2a2bd2650dd9515636285c70de93bde363849a9c6304140858e309c6f38dc08b8ef6a89f165c37d49e5887a279288fd11f09d2448a8c5d18b09e6142427f917ea89313942788eb4a88f13f475f54458d0a4c029b4c50126d14f7e21d93dea80f10ec2445385a6ee4e12922c04724891c0664484f90e014d1638787190f8d44860ee93449d2344847484a8b8d1e1872022c04515154aee3639406a47704342f38620a46b21149a492bb10c100260e6862900121882907c629246a18824b4d23b0075053e9ee817680cf1da403340cf822e07e40e180cf029e483c4b45443a4de239c5d48c17043a2f02a1fc18b04b550b6422942ca87b04bc0ed81aaa877226432554078882501aa18c913140d4f7e49c840b27bd22262f5873710c11d8e3148763111150b61b989c6a7571b1497f53a7887a0d3c2444a0f888e1b1c50752018a8e4802956c07500924e9a8b9c073013d3f760d680a6859301d42c24037806e3f72028c2c900a129163b392ac8ebf1d7c52250ffa22e17ac8844e899d1213947454dbf8d621abc30b4c25a26e122c21e83548b6f16dc61285a9185d16de2db85b11b7d05e60bc93aa983b16d42dd8c1ca14b45cc852826f21fd495e92b8a34a7a3008c9e85419888223aaa04c92d1ea5501e49a88eca7fb006400b809b170d4fce1af94068dcb110437245cb8b961bd2403c36107fe201a9f6c92f1a914a46438931c88331a6c35d92910d6e2ef420c93fd176e50245e2891310de02b45d7886917864fcc9f686bb0d6e2ef49fe8bb727922ecc1f383f5176a1a7c5ca53ed8d764a4435b8bbd10d22f0c35d93fd176e4a4435b8bbd10de02b45d7843128122f1422a89130d360cf423c89d7239a270c9f654098d762aac5579291038324640e053fd8d761adc8ee8bbca7f3110449992f8a7e71e7c54793eda43a2ec29f0c3e708f147764979430977311b448247bf8486002a20cc4190b4e1aec35b8bbd25221ad43df8bb90b6a2f0c434c7bb0fbf24ac5c844198832169c35d86b7177a4a443ef87bb178616d45dc84ad0fcb1a2c3c285368fbf10642d386bb0d6e2ef494886b50a8e28dc2568bb90b6a2f0c3f285a323ba12de49590888833169c35d9291083212dc3b684d3177216d45e187bb125620e225bc4190d76169c35b8bbd15562abc94886b50f7e2ee42da8bc30f7628dc25b87df015a21a415047df8a8e47742d047bf95562abc2568a370f7e1ebc39485690bba1a2c30b4419a5221aec2a385a70d6e) (q (ReplayFast.packedGroup 6 0x99e06682669663243c938479d92361e72428c23f10a12cb636693fe8b1701242c548798cea4e7a3c9d4870f2511a620084688e871b4443c44898912338217cc74305f10056177801495f34d9c94042ed88ae0bb21d7c8dd075d1ffe22b87fe95ab11948fd4ac5886a510206dc46701b50086010934295570ca494f45e98db617a2526d0f31499295e2228ecc84cf1dd413342a1a3a20a824a6c41327d1227620691848e4f101c44e4723847e4ada2b6c9210ad9117622e90a28e3f1104231817b923e05ec56f431b88c6249418d416982d2061c5ba4497863e125c15d87178896253238ac2591f3511b6236842c892f38c49b88ab086f712ec2d14315847608e4732826d050639ca15dc02f1c622ae415d82d99556089416c42bb9c620aea16ccac9159d0aee564802f15aa2ae4a43846f15ae24442338ab708d62acc6fd813d23fa02f422686d5159e49c454c89b305761e7c478885710e23d6455a42bb922249c454c8a230db239a484f8ab10b5e0374562402f80562b247188315290e47f4017890d01be0aec2378b548577113436a8a56805f0c54a438467159238c438b8b5b062a521c22782d9166e0aec54c846b08de2cb45b286d924e223f45b087c90e2a172401742d990e2125a15dc9b31c620c5422694870daa00ac15d837b23661c7c16c846b06b11c7e5648e310e2e2d6c18a871f290d0dee7188717092e215c5a1835f06da0c546fd813d01ba2c9421a8b3506f51c7e3cf871e892f0c5422686d5005623c439193b1092d1c8e18a86d5089a23c43cf8ac91c621c5c5ad94870e3f2d842dd846b08de522238bc3151bf604f4a43844d0daa2b24391871f0e2e1c9c57c822d08d6119c2378eff16762cc45a48b8d085e0cbc1f3928d13ae27644ed91cd1366254c2e08f591702215c7a588f124ba1fe43cf87cd16d2206a7acc3e706be50ba4a6c7bd05b10aee18a8b2b0e2900be3dd86d50e2e007401787270a8e28dc97586b305764dac26884a88e2b0c5422686d500561c5218ace31159225341168f58847b08ec11e8314a92308f411c844b0f7a0b7a018c93327f2110436a8031236552265b28b2d16c22e4e36c87d881bf290406f4b55921a2e4c0a64b4d96aa198c5a64b93a9122e4c5b05489922a243c5b24831889a1b544184b35a9122cdc1f68b34a6e30d0419b8b2496e317fc409480f8cfe203c0cc8f5f0b2a1942564ca0f15912da62d385b90b662da49b88b70862b11b418a548f8cf61bea57ccaf9044e08ac5674af9954a08b457c47eb85de410218ac7eb0629523636c88fca917237414c87cd075d51ce45d909c9727244c5c94ff38daa081a1d3d48b074e51cc7f943a787660e9c856548ba2320e9c7fb5463847608e419082590486406a9edc35f13a5263e4c784989edf1e7c9f6409d803a009404e4e3b84f6406a71bce8704e242b2718c4611edd180e36286029623071471c4b07960e071c0e881d31c812c1e5838ea1038a3922583c1cf03863e9a575c17d25892b96235835695c338c471b4adb9f2a3e5c2f58f8e92e71b0c4b943b991020ee2564c9790d0e1a440178695283a2b245758ac104362c42564c9790d2a00bc343941d0d220074012809f15921c7c33e84bb0e2e4dac0bb8adb15c22ad410d8b0695c302540a283f71c8a390c72084e7119e392a56dc92d12f21a540178687283a037c348801d004a027c564871f0cfa12ec38b936b02ee08ec11c8ae5154a2b6c04981471c8a390c71d8e3d1c42139c1378ae128c6260a578caf127b63ef427d8fb2a7b713a42778fb495e3391472184e31c8d2b264bc86870cfa1a5457886e516aa089c56440df803a00ac06f908927b552261f483f31685205e4968816a90f08fc11e844d08593dbe22091f295c32b6c0608ae087730d7c1dc4893912622347be87de8f3b1ea44848421085223bc357879c8393521c72d8ffd03923dbaa43d4871c8e06f47d25487836606c474f54858e6648d283dd4491d5d3666268907a8dcb11849b39435237a110438489350dca121c1608288990f0d841ff839a8913321c6cc84891b0a08b46054c8793e61a546438c0b0912089c6c2548386464a320bdc17b120d180e2e386f8891324bc90e8461087e1224a1b8354870310fc36483810c060822a40c21726ce4692a3fc5e30346193a44fc8a3113e1ca2301d43528de46f22d0c6d110f248042ee85470b424bc4a3f92670c0623c2a3fc5470b424bc49339396a8fb1184a0d547b89a2193244ac89510c61fbc48140f9853a034407c8c20a8f3165c0745477881a07b2494c92908c6241aa3ac79f24e940a630d90290c2d1fce250855e803f085c00f82148fdf1fcc3f7872890a31dac4288728874f0eac1d390bea8e73fdc1d48fe28133026c04c8032a8e3241c8f9857aa5331d6439884e70f01291e27685bd2532291aa37c0b3009e007a9e5c2170842082a826c44710e24f2a3c9c6c7089a08241c08fcd042e0854059801e8e77112c82681d711de1ec4394417b8ee223bc3c9817a808b1cec2f68044a4cf1e4c3b98728920b29243ef842124ce24143f18f7ca8db11bc8f8546b896203642c154518bb21b5c31950638882418a0c2c0530afe12fc3a588f0803f007c0c253fd803e4ff2766c01f1d994b1e00f92c68543007c1504157803e055a5c3c01f170d380e00f8e02a52f007c94b41c1803e) (ReplayFast.packedGroup 6 0x433c19686291012200486390cd110639cc14183d7203a27b4837920d00864dda441d2ad0092194495983171a8d0e16143902503aa0e12107d0cf220643dc880820f1d0201940ea86210bce17ac08690de8f973aac13890588e7308dc1388ea71d52211439c87cb110516162c28ea104e2413a2c2c26f04f639aa1cac9ed13e2352c4e6907c8727179c2f5936b1ce90e1603282870c4240b42f385eb203e015c9b542cb9d0a40bc14390d284a745ac137908e841f433c7408287205505ce02a8252814348743c1892f06b100de3c288cb11921dbc3b4876d01422b5c5928b05006e43145858287025e4084028805504a60bec1c28393057a10b41078d7b18424d649e59357032a0e540b94037960a1db43b788cb01422b5c59288bd11921dac3b4858504f609c48aa915d22be412c422805105960154799915904a60bec3c88733070a0e4c15e842d00c608dc3c2875303a200dc235920912b61fdc6a58259165d2c163b6876f1196028456b8b250ed63a7473b8ec504de0ea473387f700aa004c129839324112b5e5828ad6964b028445e88cb11921e143b5876f0eda2c948628e7721ce43948748f91050e50b42f783730072408486b8051059e061c78c8551164f0aa40674b258142232c46487850ed21db459242bb86c20aea592c58503e22c1c48c8c9f0f9a48746354585a2b609ec7604247884e47da050c8cb11921e1459280a1048e07b4053424780924acc10940a1917a232c3c292ad00ea16141ce8309048e02822c2c0750f0a4ab445e88cb0ed61db417c8585164e09bc83c90771ef650b482e4b27a2ba457c7d1904b06ea4512592c76d0ede1dac46588bd0f0a431487390e916164ab403a8f91285a161486b4b0b8eda1dac3b790e9218a3fa41f083ab0fed2c16582910b04f642c2582c277051a431256bce8b1d3a09d473b47f78f0a1fdc6c8891921191fde3c187851b1e1fdc3e6921d1a712b3e2e392ea959318a498f93488fef1e145648d7d0f06363c48883430ede1da43b6875318021fdc1ac82e3159e441456a91a6959f24b41168d8c8fef1dac3b787690eda1d4c89f913d224e42ec46488bd0fee44c489d89f10c524c0a564c7830f0a363c3b5876f0ed22b3c1a48d39125e4774a328d8b1b221f3484b94371802320c0538cd90286023c7268eef02ea21c45644ad580e243f43fb4acf8f0a34643c18d8f0ed61dbc3b487190e1e24bca328d91159e1b4436387c71b12363484c94190f46243c1c688c521492b3e497844111da231489b4ac9921e260c6c6437586ea4a72560c7450f2b1e54017401d803a473a468c01d11a1224e00e889282f700740bd471f803a1c7a482c01d12092af600e946e8b4300742d04099803a026255cc01d24cd1fbe00e87ee913f007444f473b803a1cea44ac01d1129007e00e801e956f0074a404381803a0e0255ac01d15792ace00e93fc94af007452b4ab1803a4b1a150c01d0541055e00e8156954b00745c34927803a4a5a0e0c01d0381239600e8d2a914300749e14195803a0652057c01d015d226e00e942690d700749ba40db803a036a416c01d26311fd600e87f48fc300744934313803a0c4a3d6c01d11c91eae00e91d085d700741754729803a4c2a38bc01d262d186600e92aa81f7007407d456d803a15b22bdc01d114115a600e91a4892f00742bd42d9803a1eb215dc01d15a90a4600e87e0847f007444d423d803a3e2211dc01d243d08e600e8fd281cf00747be40df803a1eaa04ec01d10d500ce00e8568805f0074394402b803a00ca012c2050842085200ec01d12560aea00ec2bb005e38c455c8025003a00ac06f823b04720274142878b01410276015809d03c637ec16c409d813a00ae06f87171c6200bc11d823900562ae455280e707f225b471b8ac90f16233c5678ac10cd2037c11d82391cf900ae06f87171c622b240158b25164e0a441128b04805708ec06f82390056430438b8e31005e08fc55c8acf12262b5c11e8f4d1e6a2acc55b946315690c563689402852308e411d80df005625b48608e311ea62904462882d1c6e4b44375847716b500ae5648497066a00ac06f87171c6208ec11f823916b63cd459b8243052209d413b8279062a18647364291847608e4730828d05220c548138619919e1e2c5a686188057037c38b87b7005628ac24b88691c6208ec11c8335166e2c2c1218e2304ee3c0a073ce3115720cd4558402b81be1c5c00e802b145621a407351298c5244a28f9c8c52085475622d91d485b300bc16c504d85324e6279ac40d20992d464638f3496172c9458580c716a1172e34885ca81bf00bc7188ab901be113416c40dfa3e638c415d846b06a252443de892b01bd4a7e23594169c6f08ec11c8e65062a38da8e7c569239d4a060c380550c3948862ed867709ae50ea8e7c6cf2442473a938c6d111e1497633d86f4a10324b484043d587aa0f3c21651fba62a50728c2c5930a793e6e39087c69d9b01cc2c24ce191220da41ef48d18d9a21bc49587df0f6a1ea447688d108461e0c95e8728971b17749004b8190de3d2a5bac44d25852da623a936b0ae615ac5b2c5ff0d6506ce00d8017035504b609683ab03660622482d3c32271224e48c889312092aae22b8aaa862b0c7c18a4b618cae51425aac6d328d52d2621d9458968713cca244b3b89f24da259ac3eb27e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2631480590f0a1dbc06783e90012179c2f6810d21c1033e3b787530fee48148708039821200e40c340a18c520734038826f07522914310920513e227d42f389cd03161c1412d87cd214e04348c940598ed61dbc7d78f971f9609bc13d83a91f0a393c01dc7f705f20c2401cc2c71329004e01a8041006e22f446588c90f0a1dac3b787690eda1c3c3a980130072028c01d8f8d1f62390403882711eee0424834810d06da3eac2f39484807700ec7cc827b1ca100ee01d8e3d00ca0a1c0ea923b1ee500ee0388629108a0ea41074039802600d40208037092222f446588c90ed61dbc3b487530c3a00e401d823700e201647d88fad1f4218a442293490e6e0e5202cc76b04de01642f58f791f720be418483a9058e26543fb405984de01c43c2876b00b235ac17c83f70c423e1a01dcf8d15b63e647c7873703a6483a01cc0391f1a2b6c7cc8f8f1c7a1cdc0ea920e807301c401d85eb007202847d88e4126924d1c02140a180e209ec1fb86211ca100ee721827b1f4100e6038803b04f6394401c8e4280773ec47d080398e6e48d2009c035008200dc45e88cb11921e142f78013007209bc13d80a106e6073401d861d1ad632640f88059873a1e143b787690612012c15e82c7256626541cd87f7084e096418e8d44807700d402088bd119623243c2803b1d9a1e1410b84270842119c235839b0fee0964699403b8ed639bc0288109021a38cc90891db076100e601b801300e217bc465876b00760164387876d0ed21dac3c288c9119622f4020803501461f2c7558051059e04240c380391e7215441b68b2681473b348dd804d26d635ec4be403b80e217bc01d8059838e188201dc969229d004e2f7803711961e143b5876f0026434c422803b21861cdc4e38375241e0db480e81cb05f239ca01dc76f0ed6434c31487530bde0b5c7f2803b13e248cc9b1866f1ce606b403a899a80771da43b790cf0ea640643ea8e731d9a3d9a009c0370ea617bc16b8035008222f446588c90f0a1dac3b787690eda02841b981cd22063fc400987cd0076033c48c8dc3193e4de430e85a500b24acc8ed403b873a0b2c6b593790c3a3b342d24013917a232c46487850ed61dbc3b4803b08e20fb43fb801301460e741658d6b1a6618742328ecd0639028e3c280a3058e2654067c1090c3a35aa051c7830e321c3c38d838d05760d4a01dc03b0c3a36746a28d6b19320d241ce830903e100ee0518187055200ea051c2c9059500ee01d839d00a20b3c02c81871e3a1544163803f0736109c067821725663a1201dcd331aba0d2468a4035808200dc45e88cb11921e143b5876f0ed21db401a803b014642f485a90ad01423e2a051c34306720cb405190c921a23e3486785ef1012200486390cd020e18747ef906f1ce60a0c80e41079b3a35141a48d2281470cb41a1803b05020a3408380a31d06028471e4107a1ee43e47ca902510122004a1690eb21ea41bc86d40a38c520f440518f73014240b2051c2f90612012c22180a30736109c54a91f91a7900ee87d9103217e434c7cc910710122004196828d050217bc877800d1d0a00ec8174035808200dc45e88cb11921e143b5876f0ed21d4c01a81071f3e446489991410bde09bc13d82d7208a3a5c7fb82f90612012c03a844301460e6c64384270fee120c54a825907da34f2083c32d04ee09d41368eab1f6245bc8bb917920b217bc404880122ce003401dd05520de0c5c30e8d44806b00dc0388041117a232c46487850ed61dbc3b4876d0e1e1d4c0b9838504ee09b401a8fa71d4245ac827916d1012200417c884522c645a41b689c720de452201ac32d269227b490680351cca3a9c7548e411012200401d8e9f1d4a41bc9bb40358c520f4401a917520ae41548f38f69020e3cda01ad34913da483401a80a3035a18842f385ef0bd64dac7d04035806a4cbc1c943d180e601d418b86511a8d0e4e025804d20910e160388f9d221e445c2f79349070a18844f683a7035a354c90680750076028c026910882e7010401b88bd119623243b4875304de09ec13a83a90fee05cc1c2903b05f20c241b09114870b01c4314934913e227d44e6818b0ec61c1412d88450f9a44ea0b9ce951d1e38fc050c5ef06e60022020c037117a232c46487850ed61dbc3a980a1008201c41c2817304f609d41d487f707c24ab474a8ac91d1d083e55f934882e70e1401b804100e2028445e88cb11921e143b78769041e05cc743910f222e09c41eb8e6513da48340219109021a179c0e8862082e701c413b826d1d423a9c7548e6526922024400884502e627b474f8ea506da4ae4837888926ed083e1c28041014200dc46588c90f0a1dac3b787690eda4ab41f087f704b2083c78543858082028401b88cb11921e143b5876f0ed21db41c2911922de0cb413b8eab255a220c3159002870b1e143b5876f04f609d474b92ad07c20e9c3fb4041814200dc46588c90f0a1dac3b787690eda010487d90bf21a60cb41468e8511064ab43158ff08083028401b88bd119623243c2876b0ede1da43b6870f0ea6256c02092ad07c21fdc1d383ab065a3fb4107c6291105010610783851cf63a0c7388629050220244008e611cf239fc02a906f20ce0e4c9bb8e250e6e01041e883f1241d0e160328385051a42f485a81d50c42179c2f5810d2709256e85690c921a2) (ReplayFast.packedGroup 6 0x1b6c247849306ea02f413b8560870317d409e8ff286eb08a417cd1fd155909de2478495092227ec4ff8a1b142a0be2125c17304ee092c5c7822915b1092e0b9824b0eae2c7c1a4c22b1619092e1a4822904962ab21a4c173163e092e5a4824a84ef05cc13b8b8f124a05cc18bcb5d05ff089c5684277845209dc56c42f98c660a060d785f484ef08ac1148925157508de288869883f74d448fe8dfb157a28e20b9c17305fe0d24140823703f60be413b8b230d920e2493480bd027a0dd4184c48f092a124c18b417385fe0a0417c81730caa0c2432c897516250c2617f8281102e25d458c42ff869207ec40b82ff12b22e1217fc349050207ec0b9830916d649cc8de82ff0caa513a184c2f90cb20bfe1a48281046e07ec17c846105fe0e04301840916ee2b645a080c3061211cc24642ff83f646f417c8491286a05f435f8173091e1254939892905fe21fc31b8a1d142617d42cb8281046e0be42f38173091e124437c917b0d8a07e417e8f408703205c37281fa869307ec17c8393070207cc35f839b0cb20e541a4439b8db623740288a1d03f60be40b9943502fa0d24083865b168e1a7c576438187020e4c14086c70736195437b439b83f64aec42b86db05f2123c24a84910be6284450d8633072b05f4a1a4381850207ec17c86bd0c060e0458a4393902e0e4c58c838103f50e4e40b82f90d7e0a0411b81fb091e125424986c70e124aec507879f10ae2ce40a385fb142e27ac2af86f90b8e2dba140c93b03f508de0fd893b046d09de4ac81fa846f169c3b241fb85f2205c0fd8173092a12442498b4f16b2196413b8ae907262d9c46e86db0d3e2d1422c88810c6228744a88a9b11f624341ca85a7046e1be458686b505010e5640b81fb16b20e4c5b386db04ee2ba434f8b4508b2220417c8173169e196424a84910c62254454d88fb286628844f4848f0a16200c4fe8b62872707ec13b8ae905af1a548df427783f6205c5ac82d7161a07cc17c86bf0286123c0b98b4f0cb212542fa8a11070a2d9c50b89e91bfa169c13b8aba870b125424988dd0db625ea16bc2f9102e07ec5ac8173169e19642f38385144227a455d82d704ed0e1640b81fb16b20dc45b386db05f205cc5a78659092a1244319817d02fe0d4a1b8c46f0f250be60fd837116ae1a1c1b881fb05f22d9c4b98b5686e3154c1b843758c062dda165c49509220b2a1b8c2f912b22dfa17cc2f903f60dc45ab8f5516190dc617c893b070211f458b42f986e220f417c437185f2205c37242f983e6237440b81fb092a124c5ab8b590db60be21a9c08916890be617c8b530d821aac4f58687091e124c4968b910df61e7c2d3855e8693237436d826e862f1af42b0945b0be90c26247849301861b042b042d783f605cc5a785ad0b722d4c16b8b62831b00fc0c688e884df1254248826e85ff28e42cd919485f31a1ca2a42f790c60a42177c93727550b5e2a385d30d8a1eec498938f0b0223a402991d6859f11bc39441fb83f625e2165c05105fd09de2478491012214320fdc69504ee00ee36486870d2a50248fe8dfb1f9a24b450781fb02ee08dc1098591007509de1658add044209da165c21d044e2ab2164c4bd07c6005c9bf42c7a3fa4c54a1f42bd90ae502215dc85716e90a3644a8ac10d6612a40998dfa850f05540ca428394722474a3c8dfc850307cc4b14277843a2a9a13ac361035109c6268864d24964ce42f085e3104e0bdc3d584b50c3109be0288a1d0c6509b650e8253942617d211bc6c90df1083e2a785370a7e013411e418b925a1be20bdc79f16e905ce36385ca82a32ba45ab8a2b1619041e24a8491110218e2082c4d124c64d52067c6c5245102ae2fc869d0bf9028e1b084010e9a08fc04540a181f6086200ed2210d9e007202cd2210d9e19dc2ed864b003b1364924854d0a9e0072028c493092a258a025c5c725e10116365886f1b7e185c9cb85dd0f5e00ba020c44d0daa3e0201fc57521e500ee58786b2807310fca3e4037889a47b201ac79f121a2902009c46308821b440bd401183660eb2004c7850ed61dbc3b4876d0e1e1d4c46488cb117a00dc2488041006a00240098011219245bc7d3916b046e21144b491490072028c2c24039821241a4086836d22d2179c39987911331004646488cb117a004c3c2876b0ede1da43b6870f007243dc87d8f95108a50b41b990db00760144084818720d2043478d82c721ea179c01f89950e661e4443087f714ea29f41f8875f129e00440a8403ba04a0a1c0518e7a8073232446588bd00261dac3b4875304de00e42c290931efe094ca1683a920c23b347ad82ef15a900e613d88c9119622f4009876b00763b74724942d07523acc01c87f6807722f446587850141004e3b5876f21f245b48dc826f04f60ea4848803b1db5002601a8041006e124445e88cb11921e143b5876f0ed21db438787530026016400490d122f245d40388629269227b44f8920d139a012c82b80450e72028c8a6404b80e2014479b804b1d52072c31085e70bda04348a6404b80964acc7b482ef020a02aa004c013006a010445e88cb0f0a1dac3b78009220e09bc13d90ab1de2028617c830900960b1c959839b084e29fc1084009919622f40208035002601640e6803711921e143b5876f0ed21db43a98629014200241ce902d06e235b463a81990ca1)) (q (ReplayFast.packedGroup 6 0x32c7038051153250c443f936e820f0114003810716fe198c32b8b6b170a134420d82cb04a5120e595878b0b9a032c29b4107808a041a20dca41091e12448fe857f0dd2460a06cc0d301b200aa146c73f0e7a2dd20a8c4d90c99041e36a89191ea62904846886310da0a32022c007008a1954226941514562c0c32f8059170901162f3800723ba041c0a886d9020e106c32a8059089a49d43cf8a2b15ea1974576804515de16bc84f921d15c5011625687430b8a011426987e488372e045158afe820f47740834059889a49d436785db00b248849248fd5111e1e52204cacd0cae2b2a1ebcb590cae2d5a1e8c0b303d64bdc023802a820b23ec47e887f0f920412173c5db0d9e084c9e582e704790c5ea158537095e1eaa07ac29923a9001e07a8389000e0c5c1e8822d04562a9a1e8c00715d20c5c1148aba875b103c1d6400787a203d400383b116b23f3413743d1862e03d4003822d07622b3218bc0f5000e05cc5c1831715f60ec67af8dfb1f9a055430c431782e60e2418b43ad925608e4342889926e50e560b983f507ce2bec34f8b4a8727290445f8b74871346f42308385a3fa37ec55e821486eb1b5438f4353a6ca18620b0c1990d0a0584a3b43498bc6068c0ad920a85f3176c43792750cee4fea165c22d15b1094e497891916cd03d61658b0d000e2c648db8add02e603d458f400784a6001c17c909716190c2643f891921390be612982cb82e62c7c1168aac84a7001c0b9825305f22b441658a2b04ed0b2e0b98b73091e0b2c6fd815f02c6055406583091c16076c435430982aa057c0b98385171e186451c42cb8daa05cc247849313f6284418482cb0ac2159c2d9879f1e922e22184c173091e125409e81630bea2dea17cc00704a60c246fd86d7091e1254248813d02be058c0aa827705f22db2184c00704a60d240d685b11bf604f48fe80bd061208b484b815086932b1c35c86d7091e12542488dfb027a057c0b1815515960be62fa8a11143618cc0be886a859705cc05e80c5041a112459442819f9a0a1a13bc17304ee2dec35e8b7284ef1adc35c8b6c84df118439440a188d60282129c007049737ec8fe8fcd01a60a1a003c173000e2bec56e824b0d6e2bcc8ee827684970a040b98afb09221254129887f1a5a254454d88dd049650c44868ae91ea622bc3f8425382e62bec36b848f092a124424982531a5a28744a88a9b04de2c0c46e824b2862258c4878ae91c1a2bfc9fc91dd019509be0b98afb0eae247c13b425384a609bc140c1fb160509be0b98afb0dae2374137892f04ef2ba41168aa684df113436a848f092a124c5208f531492215c57985f31422082c4bd857f1c1d094e226817315f6123c4868a410eae2c0c4898881121e23d45748ae715fe4fe48ee848515de032c4128833154e16c48c3424b8dae12542488d2d0596254420d8dfe81eb08a4556400781ea001c0bf8395045605f41a94185830a4802018d42308c210fc520943700620b041aa842d026203ea083c22904562aea003c00701ea041c114822b157600e456391fd017a1b5424884950dae18cc50e89cf091e124c35c8f6f0acd06162ef8618820f2c5c8ee834881eb001c0b98b1f16f603d45c7846f089a2ada07ac1730c2a2cf40078b4b089a119c55b400f8db61164440817f020e0fac1af8990800f05cc1258007163e003c2f38173091e1b5422680cb041247f409e857f24da49c44868857015628448e685c11696119ca0d40cb889a1b540c28ff300ae03d425f874716e9003e0b98007163e092c2478491001e032c8be8eb300f211349b040cb8db6237412986230bce123c2488eaf02e6032c36a844d1bf63f341368e9b037209bc72b86bd010604bc5b9831302ed09b646388cd11d9094e31181730bce1a64065848f0922147c1d686b50d7a2dcc1299005089a37ec81889df114241fa129c173089a05f40bf8b4b08ce082c108823780e6282a065c173091e12447058e071bb6147c34c400f82e6001c58f824b001e1af45b9817315a2089c01c8b5c801f1b6c2478495092206dc0e1826d0c65001e12585e70c4605cc24784910762001c7058e070d32147c1298dda800f092c1d885e70c4605cc24880070d32384c14082531bbd001e12582770762106c11b86db0bce188c38387030e16124427082f9001e14442898e1d01961e045288a5b12ce1e940038e1f0afe0e4a129c6b7091e125424881b7038609b45b040cb8d6e123c24a890f100a23f40e182531531003e24882f91c26003c4878e19119a073c702400f8922384c2948e1505f2138438387030e161e045288a5b12ce001c1c9857f0f4a385a003c00f000e046c06542f985f2384c2958ddc85f3144428a8dde850301e49bf9292846f1adc12586db11ba123c24a82810bce188c0b9848f092208dc7048e0b1c0e145c34c42378bce188c0b9849105f2384411b8e1a85f3124417c85230a1e384a17cc5e70c4605cc24886991c260be46f886430aee0dd217cc1af038637cc6ef908b009a1c7213bc6b704961b6c247849307120be413b855e85f30e2435b824b0db6123c24985b105f202f413b856687631adc1d6c6db11ba123c24a8281870a09bc508828087130e24125439382e6123c2488de71bd608dc6f24389871216c42d7879f04562ab4a2e8392873724e45a443938f3e3d245b143898d6e) (q (ReplayFast.packedGroup 6 0x124c6db88dd007636942d8817a808320c47a98b75104201020bdceff1ac647f405e8dfb02aa11348e28fcd0daa154c34f921d0e520a1c4358d1b1b020afc69f844f016e10d41af82990c2605ec9da46ab891e20e234cc54724f61f8224bc1d7092d0b1e5c082c68c730c7c41d43d580760f5431c8db31ba6053448686371bf647f47e68a2b02aa37440fd8dd50d3234a41258dcd24aa48746a8469d81ae00aa31cc3d5007608b41118db519d207ec31c869d243a34fa34ec44d238a36b46fd815503f636dc7e691fd0d32346c92a824b1b491a6606881948c7318e46da890f1b6d0f56332803a8743213c09b84a8863b10041d04055889611ac14e925301f2040489c890507aa464406b831d01963fcc3fa8055051a21b43e087508cdf1f043d8802e8ccb196c65382271b65196e1168229192118e648a89131bad18ce2378528857f0afc3194637845a088468146339a1a0cbc68d43bb88d60f4c1dd80fb042d0eee0c7821486eb0eec54d42eb90e60bac3f7837487a711241e946218f9a475230bc7290b8a12c404d85408bbb0d3442645a58b4a1772051c44306c2065c2338f6110ea055c05145fb881e249461245f98a164daa003c00712fd1776003870c8b4b001c4a445678b0e264c9184485887a121224ac449156d105e2a7937c86eb22a4485436f86be238a15fc33b1aa904c62318925150100ee01d8c3d26a228e421f8bbf050630e40988225182904c60989097174d04c601d8c3d043e08ac5df8375182900ee09889810262124460a82bf00762e9c10e8bbf125a237a15fc1311302124460a803b174e08745df8a3b15ca1e4a098cc3906de04c42b38c148263425c1b78c3900762e9c10f822b177e30546fd91fd0daa3f3423082bf02621c5a1b7cc390076125484b8c15044a2efc77f8bf706de0f9c6038f61105a00dc595835686df425c60a8225177e37ec09e8eff17ee2f542188455082e00ec18f847913b226cc1b7885710624f621b7c43106dd125661c8ba70456305410f8495177d105e01d890d121e1bac4898c3b182a2d242209097069e426c5fb8ba717aa090c10f800b177e20cc52042bd82fa498215ccc6104c60204930403b8076260415c403b882e30542d28bf7085e0ae45d3821d07ea2efc3c98dfb089e119c235813d180e2f9c01d8a3b18760cc423c89d913660af47ac403b882e305415c821d177e243401d45a5941e0ae220bc491057330e415c8417182a08940fd8bbe887f37ec55e91fc882f0ae42318417177e10fc388458588c647fa20bc2b91872087c5d3892510850ae615c921d17cd0ae661c82b9182a08ac5d38225177e30f4489845b0db223746fd91fd1dfe04f45fb842f0ace2f5414c8323082e47f405e8c3d187626843d1824b1855105e21780bd1e9224ac7a5879f082e3804823885714d5159e1158ba7044a2efc2a9cdfb1f9a47f40688286857330e461e82b9177e154ca338bd48aa730e461e82b9177e47f405e86d50aa630ec48786d916fa2fdc21a8f6f1341154e61c82b90aa62efa2afc6d502e1154e49c942285731b640f9821f174e11848fc8bf7086e0ae461d890f0aa6484c5ea45538f9a0a6419389d323aa0d7c0758f61180d0ae649c821f10862e9a120c79f0732090415c45299232075c25f45118da202b42a387c50d66212c96f8a7724b21d2c923850b803612a225fc907111a0baa25ac92d007700ec4ba449188c2110449a86e525de20d21e7c3cf026a124224ac461007200dc10b449392361d5a057cdfb02aa47f47e680a101a602ba248c0810355123e3c58a2e849b09341e29280890b0d3c49c8484883717149834409889642241f190f30e9623aa0b9c78301cd001e00381730446087c1128abb212e2a9a1b4c36920710f5e3428867213221c420680e7113223521d6d0532132111c43886ad0f6a1ea4a388497084e215448187e301cd0e5646887b50f520bfe44c888f005d0b2e3cf87de82e705cc00382ff05962d7217fc173000e425c57d821b15a10b46497874e859708845684277884a222a129c7dd0f3908663e088f0840313442a385c50b3901162e285471b321acc5aa85e30c31001e0b98045163e47f40b98045000e2d740b9804507122c7a003c173008a001c57d8173008a0bfa003c173008a2c7c129820323c62cf434f8b4b06be0e540aa804f027a02f400381fb171e08040b9869f169621ac0be8199258a2e0a100c173008a2dec58f848f092a124c48689111ea629045c488570f3e1eec5b982770ace516c2fd4107840205b41738abd0ad201fc49e400f847a0862003c173008a2c7c0038655089a50545c780591706041c57d825302ba05b40b78b3d001e2d2c30c885c84a705cc0228dfb163d041e022817314562c7a028d1ef1eb101160288045000e041c1298b190cae197458b8b13045a2c34230840f15661ca2129c045020e01448db822d161901460288107808a2ab2028c04504522b72022c007008a01441298389045a041a129c007008a0144129822d212e0f5a129c007008a37ec0aa8fcd23fa19540cc8f5f016600ac03f9439143e106a028c045000e01445658665154d041e5ab866515d1014602280070812014422686d523fa2aec9f689ef075a24bc20782d11bc10146022800700a21024565866309a22b0a028c107008a001c20486e104961b6446e848f0922) (ReplayFast.packedGroup 6 0xc9468f40bb842e10a405d93ca84e70d1c77a833b1a21007613984d104e209cc2688681003a0bec1cc86530faa1f9c10a86ad1152109c21093cf0e150e6617d80f7156a239a17dc27309a21a0400e82e70dba1dc434e8a39042e109c210842910e2168c24e93cf073208f417d854f1842235c74c80e50406226432387948d3b134434086530fce1a7435688a912024c72139c27305ce1f12139c7db05ce1f1413982128c974b6c55c42739256191413981210daa239a139c64509ae0b8400e87c10dba175c2db891911ce21c443386d516ea1e543d6828d0e9209ca00ec2e70f8a007434082130346192ca0e88e68c97176c02c87368b47246445a88c10f96192c74c86ad25b6208c478401d803a0b9c36e892b0bae239c01b85a28fb71b7449585d705ce239c2d1c6d5123224ac3b885a315260e4c9a2879484e31a043c5827126211f5645a88cd0ca11f2e45a88cd24c51f1601b88e6803b0b9c473801d0f8747ec8fe47c185ce24ac1ab464f916a2334327476f88b21dba007cc61001d0f2e17283cb07921942139c2730015003e8549383001d1dbe22d8bde84cb09944b8876f1075064e0c9868284e743b4859827322551ece35688ec8f5f1b34924400fa1524cec00744ab89a212aa3b8c5a30b3e498c2a6877125691c6638c88da8f4b443c897827d21691c6629b853f009a4d722e2c5c50e3248aa3cec7130e361e323ccc2e1259e1942046c2e118c225c41318de3011909e67468e7904f23b2a3cac7990ff108262ed82088f23504c21646538ca622cc326478584b21ffa341c68328f51dae48693b88143066405047658a6e013429f4763888647a23afc1991ebe0c160ab830484e317343ed82708ea70f8c3a58a4c8ea31344925474d8b762e4a3a1c6bb0d6e339a39cc29d253d186e2a385c90b390c5e3de87de84031a042e484d10f160c5c10042718b9a1344138823d01ee29c2019c6cd0a9a153c019823b0c351cde43786cd2051035630c80d48e67013402b81ea8e3f1b440904219889621b410c470388961e1445e866f11e1035638180d5005516d683a8bbd174a05045fa446d853a11b2106c449005616d40af820c808b1b4c022471d865e0d1c63746e58daa2264372873a84eb100413a47198f861ecc01747038e0600aa1cfc39f115e0e5a388cf5716762c848bd40d788aa116c69b40d181a2035a386c8330bad1c2e30c85e302421932384d24f009214f2383c4d711321942372c88f11521b92382c5e10c9d1c0e8f0922281af035c11e40bb8d5e02ea372c66f16e90d9e1b383da8d3b35ec3264193833a064a2dac0d10d3910fe1b394168413112435685e32392082406b817680b319dc02c4417813e4c3c039821281f711ac10b8215034603ea1e9c25907690e1612c90d48327064c01543058d0a51da173c30505ce11ac1a9c385042d0b9e1828389060a0f4c1738353121a105c115891315a62eb220bc90d082e2b4c60d4417921e2ccc60c435385ce0f4c182843f04562e6420b835303f62eb21a9c3531736114c7b58b9d085e0f9c5998bab06622774598456988921b3c33b91c9020e082221fc43f03f6306a21fc41711e610fa20bc217042610a420b8ab4887f112407e83530ad21b54599843f283a16d42f18c0f02421a0432642e787a60c14116822905ce24343728ad3192d1b96114822d121e2ccc64a42e787a608a41168c69060a07ec64b86e50426068c0d382e70daa47f4a0e80d114ad0b9e8c882e68dcb037464685b1089203f42b483530daa2ccc21f941d192a178c5c981210f3e0e4c32641058b9a0412370c34926ca21ac30c81a7047a478420b435386920d4a1e9c30507a60a1e63b84271ebe066407b8195050e04ea35acb310b5e515a182d21d060916d65f08c1b1832304c36c890f166216d49329276860b3dac35a88e70c3e31dc0cc8f5f084210a407586850dca08b41118cef19ae330c12c86e119da0c14111822d11ce3d7c075861f19de3dac66b82590dc224ac67646e58d6a239c3428f6b1ebe03ac63b84290842066430f87050dca1c0a382c6b511ce1a147af80eb18ee10a421081990c3e3dac1128bff17c2306c12c86e118321b964958305860a12be49f8735115e32a2182c68503de07b437280490f164e7442488d9060a226444d82df257e173426882a1095e14da138c5cd04e11b960f781ed00924aca35acf6b236e46f423080eb06361ad49d78703043e2eb45ce8b990dca2eaa381cbb1176a2f145e186e584b21b8619687cd23a62cc235acc61044608a46258c4718b6096449793a718b216ec3e6890f220a165c87846ab925e02d2088c38702222dd43898f9a8ccb008c00b81768cb71f246bd414f8092053a071c6d5016a11849348fcd00d900c67e686d524d224bc8ee8b7d00625074097926080db01b438b40b5816a00ec07189810cb608841138c548cb733a410d8c908c6f4b8c51b4493925a180a1eac44b149105ee01184ba81c712d405ac03b07aa05ec6d986650c6e092c77f8d77145637446fd8155089a3f348fe803b1ec6196c6a8846b077620b40508d2901c6365c0ec81db067602d41f3842d0622124a32dca2b1ec63bfc6bb8dd11bf6055436a8fcd23fa0cbc34f828710d6365c05b81d903b60f9c3098493906243fa15fc92b0d5505ee1ea803b0cb608b41118ce9165611348e28dad0d6e)))) (q (q (ReplayFast.packedGroup 6 0x2e5a169c2d305bd1c762d585b3174110fe14e8465087d15ee947918b20f514a66268c8f028e31ca1dcc3b918d21c745cc43b986620ccc5cf4399873203140618c4487332e540638b9686c711bc9a8936706c50afe1dc81fb00a902762239209123e2b7c1fe909d0f3622942bd809d0e6e1d24941416f82de33440a28cf482df05040a18d7080ab01543a2852900aa003c36c879707321ec4115821f1b4a35fc672865f166a0afc6fd8d5f0bb205bc6d147b180aa1e5c115821f0f8633921ccc91307311e5e02a87c0857f17040bf82be8e8b08a46184529877224ac59985a287872a6c4a891ea8773015442e4387a13221c422388f908161f2c9ea40558456015448683b9070e0f0c3ab82291832243c60d43c391ce0e1e1dc8055121a118422085290fe250dc5208f531bf647f47e6874525a61f1c1088797085a0f0c1c34529801e1ec40d584610a511ec61dc8055043e08a4396cbc5121e2f0a2aac43b0c4d0ee684a83b888db0c849d443b988da0b1c1dc441f82fe22048f543b988da239c02a890d001e11048ee839b02ea426c10f822927ae30745d78bc5007616d45d98bb50f8a1dbc46e843504860ee41af82991bde107a24bc44710e24264200836124bd11b602a890d043e08a48658b33176d11a644b846912de1f6c485427384e6408a144c3311979094e129891b127e075c24b886312061f8c01741358892155202ac22900aa1b7409a828907a707eca214289801e01540d5c46f26ce4d4451c844115be313c05c8288826b04d402a81fb11cd04d602a800f0f6204c44a389e5087a118c10f86b900762ecc5da8bc30dae197c0bf835f0b5e4d449b386ed035628f409a89bb08da0f4c39647b1a74a01521e9c45707a51d962378443123242640eb87b10ec915562378ab680ab08ac02a431b85460c6a14fc77509bd022e1b08467282e0a7c221887501150e0605e85550701092620e837680ab092402a86358452306a02ac63500aa003c1248f6504522f3460c85af0f462a3c423d21d17c118d602a82c70c6901560078249016a197c7b28635166608a435c8c190b5e1bb451e91cd0b822cc45ff805517c1125623384948f87119c1a9463591ce092612486350c4a11843e14635a8ce18921e9c3f107a51896114821f178909261c48248857f220431a42a781ee2282124c00f08c218941248441043e08a444585a70b5e2f0c90e893321464d9c10a8217090e211c21682a7058202e415f488b8452087c220865f0db21ae43768a3d239a170460e8bb49113110460e42498e5e09242d785b1043e2f0a124c72f0c4a197c36c86b90dda28f48e685c1043e08a45e18bb516620924396472f869e10f4230872e8c4b003c114803a84931014312408b880221c412493cf047e228404548839f9a4b546fd487b8f6a1ea411f486791b20f7c1ee8783253521864978a0c90bb087c1148bba9043208460c484f909e24544878c96909f32bc4898c94909331944878c6690872e5c1168c5c906f10c42178bc8801f487400748338e8e1d2ca0c4831a77a5072413c3370569168e22686d523fa3f346fd8a490b45208e4118d21122a34ba411c913121e347a410c913122a310a404c913176d1ffe5e6891317b51f965ed890f17b11f0e8ee93d50f850c6e23292a8803b243c6c3400f803a0c6c00744a588c608548de8441123e161456f89070172228c21681a1094a0d52351c5af0d46269c521400f801e00743e08ba304460e2462847c1843e08a41c48bba801f003c00e87c11732088c1c48c468f830e2439646a38d7227e44ea86a2801f003c3e0801c801f003c00e87e50ff2007400787e51012243c3ff48098db20b9c3fb82ff0fff31641118baa8fcb087c11491bd01d60b9c5e18baf178a1f344878299064e1b648ea42ff8b5e5182007c01d001e1f1449982fe8f8b1cb43dfcc4704462e62396c21f04522ec2007c01d127211048ee872d0c4e0b9c16380e508c2003c84d90a3090e1f943fb87c50dd21bac40082430f7e4cc400547bf8ffe1efa400cc4904462e6a3ffc939106620dc5a894188fcb05d410f8229175e2ecc2da87e517691fe662d822317591f163fc8223018a1f1462547f9972a2e7406387c48fef2e5c1118c448fdf1b64a2b88f68fcb09641218f728fc3096478b472d90e2219c530840b0e5a039c417889911a51f7622d88dd16390a9e05c91c3054d1f6e3ba929a8f97109c92f47c584b23c7a3e0c92f05fd083e2e6820e8f5b03ac8de45c58b5e16c45d5427189a209c217dc5470b8900c684b803080230774008427384e60bea325caf70c950f2e1e59336892f246424b43d792560f5a3cac32720991d36487874c877311641dc43ad92320eb21b4c89106d104c621d81308ecb2464a38401591ba00521dcc17f0771167e5c0943e894b246c1298447094a027435688eb0f6a039c44f9278841f1a04268878b2622083c3b28a02841f1344340878b0b3e083c9bd44a5888e027447644a3894a128c2d247718532127239bc44710f623aa34ec1431ac10e5633b83950fbd1536218948285ff016436a8dfb1f9a29047a98a0d02ee4b543a288630bc64ef42a68ac105fe2de200ecf6b05ce239c00e80590daa47f46fd8fcd0b47283498a8176893b10e40f9835f131d0e666d4890f1b550c966178c310f9a2f8a17dc2fb1a860cfc68542fb8666) (ReplayFast.packedGroup 6 0x333a0f3c021014605941118ccf1bf62e0436a8f4b089a05540af8281041621ac143854f03ce067a161c223199d0596051802102ca0b0c018d1dd006200a4a0e42f597fa2cc45fd42c39002087c1148bb284830b94133861a82cb2fc41148c7280430084120846f081a111c4388919097e23ac3a48165073900861208131004108165c682fa8043090423788e714724d449b38445283603dc0078927040a008423493650e46380c161836315620e7c460909c804311a401042bd85ea107407582bd077d0d9622d8ced196a33944878283864e100a120c765212e1d94051836504820a0c1b2856307ae0b9c05a84430db210341b286bb044630645988a9f13f221c49c492a3182216bc37686570e46227460943d786ca0f5c2b1c90f044630621ebc27308b60d941118bcd1832100c6088589088e21c4938424181461d9412083650507088c60d42418eca028c1b288dd08b60a0c47c890d081a07cc1118bcd08720a643ed88710f6e4264608939d18261e7c0638c0f0b5212842b189fb140a131c4d482408507028c3b2836511f2028c111892b179a10340fb844710e24be43db9099141a4e740728c111826184460780c705050d9684b8365121a1b742068eff176e33bc48788710fe21edc84c8ced273a339467388f919c648b46788cb501ca48dc25080c51e461c3479d43659dfe2edc67786d90fe2339435c85b106ca33b43a68b310f3e2a7c9e489f90ebe339c376865719d10d966728871088e2edc206892b11f20f5c1b29099141a4e7465a80e519ce184467180c505051fc64388447265249c44038cec8ecb1d9405187f1121a2d2405187650fe21fcc626932d109d1fce05187650fe21f6c02a47f190221fc46268b9f0fe6325a403c79f0e991fce36a9291265a1e7c3a68c948fe318d415f86d126524e2494882290b131e7c13986d918322f343e68299151e47542d380eb0b111fbe32b8c528fc7170464047db921a0cba3e5c25921691d960fb881111cd1bfe242849688a7215c49788ec88071b643e687a3179d0ffe233836107fe01f2144c32305110eb615f884e87031b4434c93b086ff16ec2d88ca281470e04116822501462f7477f8bb081470894116838108e2028c5d981fb1bf628ac7e68bfd02aa2fd4489869f050e21ac5f780b502fa22042e084031f91028e2298225045a11c477f841906fe0b9c05188f927121d9405a8bb517861cb45dd8bc50dae220419887cd0b5e1fbc37f86570f3e4f245de437f9dfe111c112822d08e21b745d783230fb62f141d6891906ae2f0c1bf89150f951f6e21884710ebe02d44898eff044a08b434f8bb505e70ca417947cb8f9616bc5dd47cb90e2111c206891901d20dfc84c912d103e49f42eb4365881a1a3c43b889d100e236c46a836527c905960b282ce8f8b30dc2e08c04870311c43e28915045608b44738381173247f436a81fb017a4a445d6879f0db2270c84f8a990b5e288c5d18e6901ba210a3e2c471045608b44738381265a2eaa197c6d1141902a619780a8870308ac1168b9a817311bc074909d147202e49a8419ba5ea0e0205cc0b903351f067658ec909e23aea3d8c05708e91e6e09792a4883f107c201943285a74f1c6cf42bba1e60b4a0a9c1530cce0aea20fc6db083d1e5e4938dfa8e3b101c03e46a78f3e49c234dc7dd153118fe21c8c5e8bfb1b4443045e98c7e2a721a1c34305e516269c0864b25e10e064438a6d0b11025e270809682a71af40a986670bd21a9c1c045e98b561fca2e5c44d1459168e24c814727c509061ae841d088e090447542b790ae3d2a01ac299064626dc4d989a513b20adc01a854c898724ac23944a588ce01f224bc92b092d11ce20387df10f64f9a179c3ed082500564d7801505e5104e22a944a861b06649a541538b56054a0d5c8e5282a0c34210881f121101b603681ab077324ec2fe439386664752163c2990bd10a0e2508f3e835701b44fe806d058e01b414181ab173e1b1c22584b5125a283c1ea85cb189a23bc6398c8f1e4e030c3cf848d08e64b9a0d5c06d05060e4c90e81ab1732088425a8c46835748741dc84530c661b1c22584b5125a172c47781ab0c0e1c743cf89110f9a02d436d86fe85070a0c03643d3a43a31a2141c283192a0e4e5d58221096a3162141c283058f32345d18221096a3142141c6c7058e31745cf87a30b6603141418c97243a31a41a3890d0b96168c23e8a0d1e4e313464784c318e50d1e2d9869a858f0d1c25a892d01ca0e64141921d03560d5c4888f2e83572eb41108c5a82330fcc63f406d858e11840368ca127ae110449990a318da4e9c18f8c63053206ac65688dd08b60d4c60e8b4918ae321463d8439023106ae25281aa85971e0c41d42c780da0b1c5999442858f0b1c0364119818e07cc1af849d02320b2c65242c7858e510a036c06d28be2ea2036d21d07a6324c6558ca118da0cc4a218ba9029a16cc48681fb195a3f3436a8dfb00da119c642839326664a34209842f18f61b840ad8ca715d621aa1c9c6d51f9a47f43e689d713b647344a9933f1036329c3cf80d107261c2c10943d3a43a324c63184311956328463683d3195a24443248ba88e8b312c4408c548bfb1b1c2fe473787da0fcc6384649818a1e8c32489a08bfb181c24842bb8d7a12843cf82bb0bf91a6e3ec86498d3619221a3c33d068e)) (q (ReplayFast.packedGroup 6 0x108421492750af2488a136c2c31985059e0b384b91515067e19a826c82bf0fa41304111885e09b41128288815f10bc13640a3886a02bc11280a2815f08941368ccc806300c40fd819e808302bc2358dfb0daa20b4226815523660a8c216831100820442012c01b02be0f44012419f80620abc01b8f5f23fa113436a91b3016e4f346fd81551f9a4874312886b0c26110c0cf81db03b23d2c9a292e5152235ec077925111ad0abe1258030806b0a64191842f07ce00d42a68f5913b2215c511930916e9041684b8cb481e7425c67740d799de170466b40318062035c11182250209035e15780318062187c079921d01ae088c112803b212e195c5e68c1117c242541b18c1881af4874010803108de187c0798e270b06035c3f485fa81af4d440be861f0d3e02d439183090dae3f245128951138a28fc4c486ed1c522eda018c625006217cc15781f3044608945fa8c13236e00ec90e85ba806303cc0189097044a088c312870d179a2fc460888dd243a1a7c5f08bff01ae1dc2018c0f31c4e0bb490e8031212e0084072870d176e339465a8cc3016a1b642d89237018a10d41b2845b05323dac7af819919ae03ac1af91d50f920bc432a8663235617343a842f18db223743768a3d098e24ac6f6403185da03cc71390970cae1c345db8ce50b621a7c01842ed81e61894238822d0e1a150c5dd8baf106e237422a921d17620a6419183d70d3e2ed41af83e704da153401d89d712563d7c0cc89ab05da131c6fa80eb07660bc2137c32304db0f9c20940f381e61adc1378418820b425c60940f3838203cc112822304da195408285f3182611848db803b0cba307c1d3878b0c2d0e9e61b862517ea07cc1d341058dbe1954112822303e6189432b866300763dac63b91b725822ffc227870d179a2fc48d58be106be1f7421c89d31532041460c426d81e6089411181f30c4a09b424f85f317ea304c8db803b0bba16ee5f2869f186e301434d87c4893f09b407982250446189436893f90f761c345e68bf1243a2f8422d849f291a1f242e4938f146e4b8c7ae449f8db207cc54c849f0fba17648288f6b016909b60798225044607cc312826d0be62fd461b8c13074f30d48db803b243a1a7c5f28ac5180909b634f80f304da089411181f30c4a1c345e68bf118321b6421c83a7016a3dac9608bff27b62f821d3c6d90c4a2fc436885d9093e270c42340f3855e03cc237861f0b0642541d345838cae250405a43a78c3e1a7c1d3441b97862ebc5d88bb5064e115c97443a7a6a205f431280130a8602d436b872306123f245128951138a28fc4c486ed176e16ec67640f381e60abe5de826fa12e1d22079d09701e509b68db84610c4a1b44220921d04de151c8f886b3003212a41058721055d03ce07980b5074e09b463b43a781e602d47af80f701fa151c960827306ae06647b586d1277a21ac3428733074e198c8d5809908350e9e39186850f3244d46ec90b51fea443c1d988b5226503ce38680f30d3e0e9a2a1cbb3045a333a1d3c7230b82220454d89511f9205f410a826d88424c9a079c5d90cae188c38686d9243a1a7c1ab827300621c8c2d385c111022a6c4a88fc90c621b440be84c504260854975842115ee03cc98983a704da44ca24fc14715322a7c4bb8a131f0627e424685f50a861bb405e849f0b4e160a3afc7dd210d19a6334865d19211d26111822d19cd00c636b80310e474144112822d17691c363518bc5044a306a351c223045a33ba312c36d0b890dd61ba85c08bfb18943fc45f39972088c5e945c5a43a00820b9c447125621c447686ad11d6234c93c81728b531b4c8188a568b131aec35c8c508af74a3c2bd918b1686511a2b1c8cd28e50be636682f8894713bc8cf44978fc6325a234d1352252450a1bfc5c506fe2e8a221c6d50c262dd220ec6d70b76515c99f44038e261c3c45343d78e5a2f0c5d7828317890efe383878c81bf037c534439f8f0620ac41780c9819200ba1b5c0b300550d8e21c87a3018e1a8a196c2bf19210bd68ee8be48587477466341e7894617ca0b2cbe112262fb2098c8f9092d028e658833d199500c6a2b85c08043008405180310262425c6984131a12e2f8477f81e6806300840988bdd02ca00c41118cbe8263059401081310bfa01545be87be826304c40b2c0210146059463441e78446330a0b2c22917c1008601080a302ca079c1618bf1087a0bec01082c302ca079c0518bf105ce00ec5fe836317f60bd41968a9b153a26fc4d784610d3e085410b8bef02fa03ac440878486c700840b282c301462fc447081e68587079c0b2802101460b0c319890d06c60e7c207920686c7243486583628587079c31982c285f724944a542c382ca079c051802105ce425c6b48d631eca0b0c06e922524b60bea1b1cb3305850bee06e92251abe35842d886570dda1a7c51e935f1aad079e0b280210146079c84b8bf083cf059401080a303ce243417d836306d60b0a1cfcd67121e35a21b1c90d0146514c6b3890f03f635a217dc16505f6028c010909705850bee0b281e7121a2e046fd86d516563d2c57e91fd02aa00dc43180b71ebe12a435941e783ce0594051802105f60d8c2fd82c286d7103c612436383f6079a17dd09503cd082e429836a83cf059484b81650042028c6b48d130416079c6b3420b88b60a0c1118d5f0496) (q (ReplayFast.packedGroup 6 0x606111816581da02c4074882081db05940c180e900aa51a411480ec82cb060c0b2909728ce06020c1c36d02ca0aa42e591dd212e243412186eb23fa50740058df92629060605880e9109105960b2822902ca425c11180b101d231644878c5a82cb425c05880e90e5a087c05880e91756243c5d640ed816203a43f240b1921a02c405f80b1145624347a9886306da0e7a05fc37f15f902c637186e901d224341c283d711ce1c34489841302ca088c65a8ce516120b9c913893f062e02d466188570e921a7c66b80bf11020dec0c089c10a8a0a6c07680b0817f0f5c074870d1226059411188e7121a104c65a869f19ae0c5c3a4893f10ae489c66182e7016a2c241c28ce50dc61ba405f818191020d7c2ec845b07d20dec1308363137a1f3c3e881830302284c0fa81e682cb104c07483d70e1a239c37186e9121a0d543ff82e7244e24fc18b80b502ca215c0ec869f028e17640d585f7110228444dd837a88274874209838501d20f5c38689130446339406282a901ca10d446e88e70dd61b8c66192370532116c34f8cd706be4ed43cf890d06a209641328f168827487407483d706aa1c3448983851822031c0f982a901ca10d446e88e70dc61ba40b2829908b61a7c0d5849d0a92304c4c3899f0fbe21bc34781ff0f3e155c7a243d781d20e1402a83d7212e243486587f687af11049eb80e9070a015448683d70446425c2fe800f188e118422d8c55111247742438c4b0e8a314c1f2835f267a0d8a1ebc43501d20e1402a909717462e5444491dd173a0cb45d24385921a0c54844838484db09b411c43b3880e08fc8fa43a7818249aa1cfcdfb15fa3f348fe8155016e0a1c3eb426d89a609b2012cf5f050e066401243858da2028c34c437f8052167a1aac809178907666098913186d06ae606891317fd03a6486921b0dd61b8c1aa9095121a06ac116822303f607047a6863319da330c0728ce519ae09cc65a80e914720d7c22b843505321e8c06285971bd24ed20d5d095121a06ac48a82250eae2f0a0d5c355212a243460c8be103f6070431988e7176e30445e6807d0062304a03ec633038206ac03e81d926a10d56319890d2436425422083550e550dee1f4836e86eb10d4196c24306590d96684891319d90d8e4c88fc8865b0d7c1f485a2864b14a434e831182820514673401d803a3612184c42f065228020c9c5e303250bfe319801882bf0d7c0af42f591020dd2178c787073d0bb6007832c85770bf415d40f3885e03ca175c6150b510b1e1bf806c84834b7412042c3855e162215fc0211a69082e1b68020827304e41054055835a0152157c1ad057d0a2649584ae85071c240bb418d8a460632136cb81090509262918b6882cf090c78a4163910e0e3c1e28a8a82b34fe4499883307c505462eb837a81df10d412180ee82234eb44b6410584920aca028c05101e711449f040ef87d2503a051c5c927e901f6a0a84210145016e077864b152500c624c92a10c7d00661618019212a0a2400c846f006201f42d385b70d1a016c0b18a391dd61ca49868053248a21f40f8405b85120394018807d0b6e189400c846f147203f407b823b0d1a1ca404d805a8147246443788e5097e1d1c545407d8062006414486dd243a0d5c139807c80b712cc30e83c500b501f6347846f123206ac074909d11ca44b43dc88b90c1646142eb4033971a11bc175846f02ce1ca200cd0970062006405a86790bb6066432693250eee05442ed867900661eba00cc07d006203cc77593cd238a108c0ac842102c61b3c84280a3243a1c5c10b801900a6011c3478aa5151623144328873118222bc19583510f5611a42ca883e80fb028c079826d020a01f42d88223196d01f63128bc9175e01f41634105820a088c088810503e609b407980e5014600c431282af0506031c34789390dce3d1a141cbf308c2103c4268939069a44dc14184230e390abe082826d01e603940518031055e1a3c06386e712563d1a157c225182104460828223014618945fe81110e1909b6051826d055e0bb4178822300f90bc69eb802085db0abc1368223058f08945e642af84da2ebc15782c3a3ba00c2157c22d196909b601891dd04d90a0e601875f17c509b6082822301e603940518031044a3044063868f12563d1c7a1865d0b9a46aa082c03123ba03cc07280a3006218942a18105125611cc386822d11ba339406b8cd7018a2a6422c835f1bda50940cfd21d19850416312854301462f145db8435006224ac239819f176901f62078939226e108c230884d069a2f1c03e810517950446230840f109a24e41a6913717da108c03e8c0d020b0ae41c240f3806221a4051c03114560a0c111921d00421a7c07980a319961224088909719d9028e079828905064874010869f0062179c15780a3196632c40888104814710d43248cc1014609b2157c0210dae32dc6628cdb067e1f3414c811123aa1eb467240f3850608b4079428385121b5c018921d0d3e008416181f3086e0bb4163828317b22fac3af8c0a85074874010869f00620a0c5e38bcb022247745e642838b5e487434f876f0bce0a0c3d18225055e2f82163cbd1064a2f8c1638c0285db477438642c3978a2f0c5d78bbb05fe2ec2157c6d7151e0bd2151c22523950a2601885470d9621bc35981670bbe06143948195051210842d04289842e) (ReplayFast.packedGroup 6 0x3c6e7421f801e341210cc00f1b7508360078c408417003c6e441f7801e308a0f3c92d08f90766059935a819f19ec06741ab87f20fc45ff40b18d8e02c20d0c00f182e30241f38bf8833f08fc0f3419d801e35041108cc88307003c66f82211b05059e007881882cb01e425d4155801e0b120a8c00f1a0e08846dd40f986462a5a076c8b92089036602083b101c501fe02080e30d0a27cc01bc5530082038c7af800f1bf605548fe804101c61a1401b8b2b01b20534a1c88b500fd037e2bb82fc81b73a1c886811b1e41035e0078a851a3902de05b800f248502e60078d1d066e305a05bc00f182e2f5c1918be8805300a40c9407f833a01fc9b64051885e0142020d21d008102c6496873a815319642509149115a453a020c98103f61b546fd8a2b23fa3f3405486230aa6092c8fe844d0daa46cc05b92391ec24f346fd81551f9a28ac020886b0d662dd492681db152212a49a288d715ee41ac0a840a980823d2a02ac92f003900e6007836d05a1008648c8018803b003c3a74019801e053460b400f803200e4115822d08e2239c01080e3001e2e647e680fa801f00e4115822d0032007423888e70042038c007862517363dac5ce83e705ce20dc42180b9175a02a414c854d13ae522c1d78bab0f92037a010d21d007208ac00c8021085e08b45cc80b9175a11c4473801d00aa210c13787c31739015601c84710032239c226822d045602e45d686d901ba2ccc5d18bab058e1ae402a909f0cae1e7c93a8ba48033487406d8021007208b400e801905ce00ec11280d702ca1ef449581d7127e218c34f8bb505421eac05880ae81b7008401c822d003a089406b816517622f0c5988aa112ae0c2206bc01d003200e411682250172154c5e24055803a1ad201cc03900aa487410f82231732082c0fb88e7003a24bc44491dd173a05d42da82b90e2901562e2921d212e00e4111801d00320b9c01d86bb03ee02e43868be100aa0c5c4958c13127e051c2ec865710ae17dc34f8a1126be0a8a02ac0b9007207dc00e870d044630643e6801905ce00ec34f815f054500e601c805501b603b4114801d0dba035c93793f927ae11044998c510416008486580e50fee0e6484d816681af036c00e801911c2007400c80f900aa00e406d80ed01ae028c67240d780aa007400c82e7016a00e406d80ed0db202e435c85b10dda28f48e6869f01ad03e602a82e7016a00e406d80ed0cae0c5c3a440ed834203b449980be81db06841148b2b001e323407181a104521b6405c801d0d7216c41a98467092e2a7c4fc86ed0caa19a41368c8a81b7015401c80db01da425c90e822918b2311c3a6879f01f21b449f640f9803a0974161841d23ba0982076c38901b7015401c801d01b633b4473801901f203b40cf40f98d721d0ca058ce481db015401c874d0f3e0074473801905ce02d4225841d0cae49d43a440db84521b6400e91fd1f9a059464a80db01c60bb417380fb01a6210c634823d0f9a0a6410980eb0725036e114816507a608a40b28c95089a1d3406d879f0d6e2dd44378c8e81b7188c00e86dd083a1d34a3a8aa880ab00e402a80db003a03b49fc8933055e2e545af801881db00e402a8bb701b7007407680b901b603e40d58b9e81f300741dd801881b7036c0ec803a81b7008400e87c317fe2cd40c18b9e80ab00e407c820d243a09cc5ca8bc3003a2ec40108b310f9a2a744d78055176a2cd401d82e7237a03ac20d405597862ec45988a9d135e2a645098273004202e45ca80550da2118420c8f6b0076086406d8217175e03ac3ca4273a7a6007400c82e700762f0c5d88b31153626fc4448bb511020dec010420d80722edc07cc3890daa02e407c8b9f00aa1894139803b041a151c4184273803a03e45cf862517e22cd43e18bfe81f3306436c801d0032489406e82e7182648bc60880e30cae16bc3768a3d239a2cc42e08be101f22ffa076c55f1266006405f4039807208a405c80ed0e1a425c62d40ed807208a4076403981722f1460d8273175a00e402a4273803a279c00c42618cbe1fba12ec2af001e315210cc441172a2ef42298f4e841b02e402a803b089a0be207fc92b017d03e636a801d0032086407c86d5053a1124232843f24a6505c10687f504ba03fc12340df8b924bac26c861b0da6151c9de84d70d6603642f080de814712dc05193ef0701079e0cb906c83b32cac00741ab96560152076c389017200740768c96834300740c1cb33003106068ee80b4817307ec05c88e7003a0bfa0b2c01d01db154c00c400f803a003c17380188173299c010891f08c611041b6909d189e16149a88a3901720684457941705825062074c6970e31007600e85c481631e0c31c401d921a03a405880ed003a208c84483d5075a059448a890f1836088c0c08cee82cb03b405880e9003a208c48683d5211205941d6822306ca060636a8f531f9a06046fd401d81d202c4076801d109e060c48a890f0c69060e05880e901da0074427822902c90076486801d0daa11347a98dfb1492060a00ec01d01d203b448a890f0d46306a0c1cfcd030347f4020c15510d60a0414380b70c2500760b280b101d203b421a82a906da24341ad818106ca290402085cb1bf61e7c13991fd027a02f40c188dd1226350c121882714de0a6422d8df7133e0074263840706ba12920c1c22d1b79))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec04c905507a20b7a019c7bd03ae24fc43182a10f560b2a00cc7fb00322434112845306660e141ac825901360d8c16985b90cb21dfc1bf90b3075a032c2eb80330431026e11282590ff60d642298333015a42cc04d83330a4a149c7388255051e023c084840d06fd02b601082a308a608941c285b306ca02b425884ad15520b3c10c93890f9a057c17c40ad844a1fec1ac83a30caa002404dc25908a60ccc3fd801907460e1404d877d015a164c28d90bb051e1f3445a890b043102b63be90af0caa14f4858862b1fc6137483f81ad092e3e2a04dc2590ff600642298333070a42dc28c90b10c5222c485f400987ae02b407a809b01aa4cd41b18453044a0ccc01082a30ff600641ac8259216e42cc85788bd001216cc85e83650bd608141d640d587ae114c11283330ff64cd406a409b86c60f5c22982250666008415187fb0efa14dc2a084d305c2135407d85b3101a20141b282050136035611283590f95026e05a822500322aa404d80d506b2063c12c90b921763f8c480862d217d03ee1b1877d0a6e0b841eb822506b2096485940f58efe114c2dc80ad016a0894199802105461fec00c890d019618cc10c40cb8b821f3440e40ad80420a8c3fd80190196151c05686d1093623049de8557033207b4186804910d5032e22983650b66032c14d80c3044a0ccc01082a30ff60064486844b123208641a3879f24ea0eb407a837f033231dc21480fb06c60aec2eb84a106b2447207dc6830fce1ab445488f081eb114c10d829a8197114c01082a30ff6006406e83650b661b842a982f906fe0fac02c83ad019603441b185d709420824441864f228d034602c86e50daa1f9c268868103460344a158ff30e060a0a010c0f528860c141eb87fb08a6008410c80f506fe00644868dfb1f9a1b540ad82f9086a2cd405a80fb02ee08943248a7906c9056e3fd845323fa02f436a8fcd1bf6086400c890d252218540ad879f243a21ac11287cd068e107c1b280b501a608f2182c46706a6510c07ac0f500431fec01040f588a60cfc3fd8019121a086407a92c11ebe3dac0cc822501d60f5c14c87cd0f2a47544d686a50fba0c1417c40f58432114c19f87fb0032243405a80410db60a6c0f985c505f2487411287cd01ea2b140758f6107ad171622980410536030421c82190db61fec00c890d0b8a172e90e82248b8b21c422382190c92268435383648b8716fc2768ed68517002c14593531cf116fe2de84a30a0613ac75f44a38a0e141425145bd8f823b2428484f3232d16ee35686f48b6f18343cd45b18e6e4bcc63945af88424bf22d1c5a30e222cec9c845a99c86391c27c8e4a8b4f0fe41f88d7e883f0f5c10c841f0759168e38885a309f6138c75f45a39d6a13bc8bf44918d5e1be223fc6af0de9088e111847f077236a223fc47f00da124410e8cf8892312d4111447f9302088a239c2ed028a33fa231c46308e612d45e1447388c610ec31184911832260410e8baa887710ec01d445f82fa50020bbc5db0bc605da21dc81708c51066496892f06a9102e2058e891d1d102e88f84ff09e6446a1e1d4290786448c2849124878713cc27a912e83171b1c0c5432d941e3d540bb429d853a0f0c19684190816311220cc98105390f0e14e83c3188a0ee465a840b844e2eba1e1c69505390e7e36d83c3140d04e609c86b2865b20d465a422b84560d341cf832d08fe0072196c32d08be35ba1cfc92f08764d04196c34d0902102c00e42bf9dfa3bec1498e20820b26344c589a5136a0412115c389125e2d2444482bf090605341a78473045210e420c93f923ba08ac196839e8b4324bc0a6459f8b8e1b1431b858687ef0fdc18b4589955e3db45884585921a0534106891108c505c618b848702e2120c22f91fd017a37ec09e86d527da24bc831879f0b860c7c53782c082e347f405e8dfb027a1b54243831706be0fa415982c102e20152159c43505320c8412187890565160e492801c8abf08b42438317166a08322abc0dd288515261af81412819150e112825907ad136644d870505b112fe2c686b2897314b4026936a839b073424b423196ea113411891fc85db0bb425c83b91acd12e617684b9130231f225cc2ed096a087466a400f801e4fda169c00f05a501b6007806c896f003c52344b3801e3bda0a6c00f029912be0078d5a893f003c999449d801e4e1a24cc00f2729125e00790a08913003c6314487801e3022241c00f17d111ce0078d0e88d3003c6364465801e16fa231c00f187d114e0078c168893003c6164443801e19b221fc00f0ce110b60078916883b003c335441b801e19ca20cc00f1a75104e0078cde87cf003c6c643d7801e360a1e9c00f1b350eee0078c328763003c65243ad801e36ba1cfc00f1a9d0e660078dc48727003c6814385801e36ca1c0c00f1ba50dfe0078c9286cb003c6d34363801e367a1aac00f1b710cde0078d168647003c6b94317801e2fe2184c00f18f50bfe0078d7485f3003c6b242ed801e35e2173c00f19090b460078cac858f003c65542c5801e315a161c00f19390b060078bd6855f003c69342a3801e347214ec00f19750a6e0078cea850f003c6834281801e33ca139c00f163509be0078cf684db003c6694261801e33f212ec00f1781092e00785bc845b003c5d4422b801e3532114c00f199108960078d408447) (ReplayFast.packedGroup 6 0x1fc06880f504860cec2a882a901ca0314347824d1e0a3c1c1ad8351080e0264960913921c602d40be940102a103ee2f885ef0d2e3c3c0c38f3c81eb0aa403f80d1018a035c05c829b0d82036c0a383ad02c601fc06282a901ae02e42a880e526563c1206dc435020a07fa068c0c50aa20aa41f280d100fe12bc07280f5086a036c06b80b905361b0407d8107021207fc77c898d131626944da894d06fa215c261892b075a4e74321836309423c22084c0c506e6051c789886f0759041e0c3838f078a133c1c68a8b057e051c1d640fb855202e4062835b06aa0e9c3d18a6d1e55036e068807f01b503d6068807f02cd036e1f9816681a3034406d83ed01ea060a06dc0db01eb065c89c83fe81b70aa4068802106aa1544072818301b64cac05c83e502d224ac43881730f521ed479a939d10a2109c10a83e306c6236c0ef83c71d21036e0108355055202e4062921d06a2089412c8f1712560992068c04102c202d2063c0d10892031c12e40d1818a030413740ad982608745de408d864a0c44667406985da0504239405980b23ba44018eec80b31ff44058eee808b1b0c924401d803a37ec009401d80260074056800900d2011402c814d119a22d40684059811a0162022c0db01ea11ac233805905c2135c00480ad00d21994022938b00260e24147823906b1036e004801d015a01a4022801301f6036c0a688c9051a0efa06dc0f508ce00240098389093e11ac00e805b015a10443c38069008a016407d84d70cca4e2c21382130b2a16640838235118622dc31d820310aa036c1508350820f016402282130b2a03d4233800900260e2424f80ad0822007403486652716041c38582031431041e0278a1881f7068ca0e40d1a8fe507202cc069002602b40048883001202b4034941f0026007402c801300d21b5405680090ca61ac4418404581ea108400480ad00d2507c009801d041e01140a686d501a246ca07ac3530025023600984d7047101a6009867702da057430c86cf020e4f2a02ccafd0299004e00e801300b209bc051808c80270074056800903e6510c10d921d1ed646f4230844100da0c2423482e701d61b440518013086e12641af8a79058e02ec3c883330f9a237414b806881e7050c17f40bf8186031414e4059803a0164046c00924de168400e405980121544036801d015a016410d826c80b30074004855100da086c02c829b088224cc046834f0df902367b5801d053a031421a855101ca1fa414388dd12661184004806d015a104c1af83eb08b202341158229091644e40808fd10fda486418c817d0502095c18782970b5a0ed441d89bd0f3e273c4a286a90d421592046c93305c6110404680aba13609641218f0280b300242a8806d044e0072019c92b00650076004822d015a0c5c02c825d028202ac48680bf08a6477400e817507764fe41078159014e11240fb80950942390a05fc05904ba002410e822c8157016412e8009045a02b4055821d08a502ae116831704ba050449791dd003a05d410793f908920eec0fb815909423eea02cc009045a02b418b86230712114c1fa842f03f6083422a8059077605140799139090602fc07a847913ae27648e680fb089204240fb86670155042610787e708c621fc52f40fb801208b405683170712114c1fa81fb01e644e405f820d08aa10bc31180f508f2275c4d5848301ba2cac16084630f2a522c07590a9090d03d62418453066202dc599843a815712844e78a1302a602ac15b843a817f114c48680bf0b0903ce056800900b2220a056cb3f015903a690e848281ab08a410d84688197104c10d82e681770a1c10d82d0815b204490e800904ea02b4937809b0692032c0b5886b0c32069c11e82eb0a9e02ec0368203044e1acc31e815b0c8a2a4c6bd83550b9a037c9a788290af60d8a065c0091bf649ba056c009288637ec004822d04ea121c22983ef041a510c3b5848308a60024a218f6b069205ac370848710d6186411e80b70582153c05d84310532153410189d70d660ebc322865a81371854a2140998442104a02dc49d08a60ca424140258a8e016c2c040099ebe00240cc868503de07b402480f7032a064c0ab80fd047600940bc400983321a1430f92c1236e0f94203840d01364c9465487e71b8219444078f5f004a21ac2ca87330012114c18b81f70906121c12e83bb065209641af814701321234159897705822764144858501e502661e580bd24fe112406384a1058242bc1448358801346dc96083e5080e10340cc809b264a1a14654880f004a3704435873318ee10a43f386511ebe1654a2285e1079612740568221044a0be41eb83ad00120d7c0a3835501320a8c06082b2815b101c114841304c20a0412c8093015a43ac73d811f008e3c6a056c0ad1cf243640f185ed1f2502b62dc85ad0a0613dc10f826f21ba0bc4857409b916a1a140cc8f5f0136205437d86ad0b2a193204dcc7708421a140128f5f115e22e445a888f10fe4b04206840707ca187c0cc91b701361ecc326409b81d61c1c2ca859b0136053441c883f05b20d4204dc453062e0834241848704ba0dbc1948aab03e626f44eb87dd01e60b042c284d91071026634281990e0e136447c8f5f18ee03dc07e8427084210a404c823b01361e2c26882710b9a080407481e32621026e342819902f20a24186409983d6)) (q (ReplayFast.packedGroup 6 0x5f41f2808b0df6243403e408ba5da371a03ec9371b1e0bd46e5407b879207749ee912080230c3c1e484e1002203ea02dc171002901560938481143100e6220939a806308ac1e04015802a00c4243803900aa10f48db840f226e0bec4b2803b0e5e2434106831f045622042e0813b04b203143e68a9d00b626bc15e4055807200c4243801504ba114c319820d00aa04ec2c2807b062e007401d80af066203a203dc4530866083409d858500f6120c235840d10e2479495180a1068600ea03dc4530b0a04ec106845108660cc403d8aa112ae0fb423c40558062028a01cd44308c200e49ea8316807300e411680310ff60522018c03100a31a7ca214031802a12140458054802b0054018805104564852028c0310906005494a9442806300549f8820d018a014409d82c105320c9c44484530b0a1884a269442802b014412e82c103e600540188317090e04ec00e85830076083456280e88063121c12e82c100a2005418b9443027607cc00e921d0076120c562820d1232070403e844900620eea00ac48700a204ec160825d1022114ca21840d002a0834016921d09060d5c0654015815210e40f980c501d2244419e82990f9a522c4e1862113ae2a7400a928c8153113c228845708b2114c115820d124a501a028c0512886014484a820d045a1184054887f01561bfc18b82c107ee090c20289390c4e122c211834d07ba0f7c1c1808114960342055c051045a1fec05540a9927211841608051212a0834062822d04ba02a4241822b27be0c5c22e848707d60d7c22c8439048615244d88a55239a26ec21288ff08f60eda054c2c100a24254106845b0532118406288dd045a097421c81f3064202a42438405018e23fc02d8a991536095c4a2895106ba06a41ed803b02fa47ac8ee83ba818f0b04028822d0152121c2028321127211843e48555003a014411682c104ba0c5c1fb8141048603dc22480c70d82036a07bcf5d0482172430d80fd01ee08cc24781291eee01247eb40a98ff60e8c05540a38ff603e203dc5c102c1016e22d85e911fd01463fd869f000d00b69a8807b1471001e09d814901f2001c036932900da4fe41bf802d0676155c244402d80da4fe41bf830905ce1eec02d82c5005a2dd44868857276e014202dc06d27f208841bf400781f204ec051815511c203e409d80a302b205542a98009000e489c02d400980120be4219826c801310bc21b829a800f04ec07c80a302aa154c0a980f9014604ec0ac81550aa6059c09d80f9014605540ac855302ba0d2c257818302c608a4129815104e60a6c1af813b0f7a0aa400480b5015e22040af890d06f61f243e887cf127e0f540eb89bd10ae218c0ab82a113660de42ec8783048a07d441c80070b9a297420482810f4e02a4457800c82c7030c2a98221033a42540048219016a22041bd89bd137e25dc54d848d0b820eb448686cd0e69058600480b482bb04ec07c80a300660552035c32300d60cda0aac07f02b2425c0a9806b02aa0a8a0acc39b11f23bfc072814502b202d490e80b9030606741a882591e2e4eb46f18a731e4a3cb43178f0082b302e40c192c11ebe06741a88c610fc1028e09d80f900fe028a0abc26104420eb20aac2210539054e1b2822104dd03e60a4813b045a03e44998b5f045a0e6c16093f9088224cc243831702e20394063909b07d2090c2078f0681f30524116813b08a6121c49580d901f20f940d088f910e21edc19782c1273a0eec916844901ca031c0fb84a108ee3cfa07cc4531256036412e8153062e0d7c07c8735244e24fc12983d50d5a120c42b820d0776051c7ac89b11376238c43f8881288a00ea07cc453125603640a9831706be097421981f308a20b040aa83bb072a2e444348893016a1e7c063820d11ba0cd407c82b50906267c89c89bb08bd0556160845301b2054c18b835f04ba10cc0f984510d7e051c0aa885710da218c7ac856d136226e410689bb13ee471c46e848d098e031c156829705320aac3dd848325820a4405a934d0bb22204a00824f005e17dc006862b0eee41ca0aac25d02a60c5c160892b062a0dd42244153925623e443887b7065e1034160939d0776112407280c7245a07dc2508f30829304ec0d680ab0292510a062c6db018905260d680fe81730d0405c4145817e031c15740cb85c60ca41319284815704ec49980ab0275031600e803a81574fe42208a5521960e1c055848709060b040b88317018e09741af83eb02820aca055c387035a432c2208a5527f2086c1c480cb04da08a414e80e504de031415c80aa827f007405a413b88c604fc00e838108c6010409d8154827f0b1c10d8227043e0e241aa413b88c605342388418825322841b3802a821324640a64107966a0f5a082c69f24dd03be077806c81f716f42df84a30b863af207ac0f1207903be0ba8b0681a32e2c82d40998d8a29e2035c07f02ce03bc082807f01a203d41108243067610d44d189a7013226744da89e313aa2554130806b06ee0d7c34f841280d7216442d86bd048609cc2a882a901ca03140a4813f0be217bc07d8281012616b4973850d052a158409487a10ece01ac2a285a481df01fc06880f50442154415480e5018a03bc082c07f01ea08841218435018a11b490e822881df090c19d8435134626d41bc80ef06ba104c2038f210602129204cc99f1376) (q (ReplayFast.packedGroup 6 0xde09f840f006e07740f1921d00ee150c7c5840d00fe0be414d81f9028e3c5c1d680470426061495f413f868a001a01bc01508e200dc09f8182806f00dc00a413f82d600541a0847103ba4d440a8816d015e04fa0b6c01504421034136416b811a001a0b4c4e10f01059e270846482c7138421f416189c2129a0aec4e125150566270841c82af138420d415589c213320a9c4e1256105262709288828b1384264414189c2092a03dc4ff00f504f6280807a826b13f403d4093812601ea098c5ad00f504a62dc807a824f13ec03d410789f201ea080c50500f503fe330807a81fb13d403d40fb89e601ea07cc4f100f503de277807a81eb13b403d40f389d601ea075c4e900f503a6273807a81cf139403d40e589c601ea071c50900f50376283807a81b7140c03d400189da000201ac3610069035e64d80f48113022429440d583b616da069c647074103463a084b88197283c00940c98e821ec2063c07b081617941e140c589ee01ea05fc02f021102ee3558d49016902e634386ef05d102de2e880148123024403d40a38ed2207c225866f109623b2050c1f1160e01b204ec1c3038e3b6204dc5ab00f501ae03d806b145e2bc204ac0790b1a011425d408d8ff6022e486814d0029000612584b7141200048384089835a023201ccfaf03863aa201ac401277d00c604a807a804b0be41c281070431006e29d85a300f50066009801523fa07ec90e801900360c24036837f01a600944868afd0b09009603680dd091247f405e8dfb027a00d41a9846705cd006e00a921d003247f405e81fb089a089c10c802f0276053401087cd121a0a8c06e8365068e1e7c00e835324ea038c233841e803308941138468802700540098019000e1fec408809b24de1b548fe92910afe009490e926f044a089c00d4025902249bc0fd80070ff60b8c00d822702b5006e36a929103f647f403683130af215c407e80250d6500661b08013088e0064171831b080206943cb80312885006623383610026005400c83fd24de37ec1c882308033111c904829708ce00547b580130032006c00b8fcd2886035404e83c10aaa00e405d831f121a1aac09d86db0c4203ac63c82108033119c10b82a70429004e34f8013003208ac9c940198026005477f921d0339004e0098015000e1fec0a686ab1dfe0b8c1999097030624640a887cd11020d6400c913d05c6099c04440199dfe001c3fd814d081a060c19982e3116622c46f1928500321e92044c2e306b24e32009ceff0025016e250807a802b022c02d808908020d8400a86d523b1022e02d808908020d8400a84450daa47f443882d525210226243805b002a1b5407c80b90112478c3fd84530b0a0834116813f110205fc1cf83bb0136016a044c01516fa016e044890d00b6114c00a87570141022604580b7002a0364441808901f1022e02d8453062e02e4106845513a202e410680c500b6114c22a80a3002a03644eb91cd11fa022c3e48483003a44e40808739079e091a05cc1fb002902de05b80a300b6005406c80b90abe15a405a40b98146125400a40b7802a04d4051d21d0582120c017801500b6114c18b80d9045a0fd42a689d7239a04ec04581fb0419022e06289c280b7222402d407b80f6022c1b1898100f6028c793407b8772028c03d80b70586086c0fb40b7907a07dc497814d0ff6110418580068147022c05180b7071228ec6d040b781160e241b140a3896a022c1b187fb0b4207da045c08b1302022c23884b51e4d022e0fb8221011601fc03d40a1805e1612045c0a1058502064c0806c80fb0874036406b8b5201ac7da85071f6d01ae28084fb1f85014605f8cf501823492020caaf03721622017c02f0ff627f4003403387e2355a017c9fd111224ac01782390f0603fc0208727016900be098802f0f7a1eeca2184070f521ed42338197033e3384073825f14da0d44035402f9e9200bc4b5848500a100be4448f49125600bc47786c700a100be051892b011602dc436802f00fa020441c8f490066108c21084410172173ca2140b987660d4205bc92b1e924204a0c80508147028c3638f4901570054054c8890209028e03e892b04ee23ba040c92b011600cc3c38783005e2224040408b90c60da435688e881030a941a840339e9224ac098807d242a20ec019838d010201ac3c1878700fa24ac18a92f910c61094064408180fa24ac41d86c72102230c37b406b81ca005405c806a80fb1fec4fe8007026202043c1882b0472485403e8033011501f604087fb13fa001c495831525f2231403e88c31156108c21088668117005405c838d01ca01ae0a2944300d63c1420380d707e63c82040c7fb13fa001c444808113fa1fec0038f4900a1020604087fb13fa001c41292150f6a1ea411f87bd0f7624ac3938407016a234c020886300fa005407281451fc202dc7948f1704fa3c82040c7fb13fa001c412921501fe510a007c00f058a0c240a383b0801f003c079826c80fb21b417b407b85021b1c49683b90f1e3c9a008c4df00221dec3bc8775222500461fd830f0792095c0be83e5002201ec29f807d0ff6022c040839907ce082c17a890d029a07da040c3c90102217c965408b8792246404540a1844e07da03ec07d0142248c09d40a187922484045c08110be0f645dc8a7280fb0f24003830f00f614fc00883c904ae) (ReplayFast.packedGroup 6 0x166c06b803700e61c045058f0480bb0144311800300e6002c02280012076017481b85210a2a166c81e90352082035c39881cd0eaa1c040b48f751e0a294c02480b3139600ac09981210282080c2a8935a80bb000481d862b1f9e18a482283e500a20f6402e86fb11620a1202ec001207618ac7e780450c5241141ec801501820a12028c045000240ec299851b0a4e40f481b903500a240cc0e68f7500ba18ac2c58fce80bb000481d80450a6640f402890330a4e40d428d90370eb209f480d81cd1eea0124613858b035a3f3c0b1806f0231014602e8f75008a146c81b8071012a011428d9037006e01740288f74812b000481d86230c56034202ec045006e01742e8806d0002071c81d4071808a00dc02e85d100da000481d8071038e3dd2038c0450a3640dc04a803700a314cc81e87590a4e40d4000903b0092309c80d807102aa27c491981590bce17ac02840d1a0fe3f3a02ec045006e149c81a851b206e14cc81e806700ba03443fd929881cb06ec7e740d1808a146c81b8067002a14cc81e87590a4e40d4000903b029a1aac0a489ed241a0e2c7ba858b0fa901760228533207a146c81b87590a4e40d4000903b14a2293c9069287071605547ba805d2741019e01b80012076188c3158067012b000481d86290c560394822406789ba3f3a028d0430722053a022c0012076011481b80f9207a039c81a91bb01e6002c2e480012076011481b80f9207a0144045904700ce232c8194067800240ec022903701f240f407390350e820144045904711624114079800b009a298c80d876700e20ea404a825b2566019c3f58f50812b000481d8045206e03e481e80e7206a014404590471162411431480d10bce265c91981d308850146000903b008a40dc07c903d01ce40d48dd80d10d9603cc005856b1fbe4f0405d80012076011481b80f9207a039c81a80d10c524114458847c808b000481d8177001605e42e385cf012a40d409a903d0eda1e340bb800b0b1a05e4000903b0b8e025481a8135207a0c0c022873d0e7e40fc82185eb1ab2011c78281fd0aba30a41468050812b013404a417980f205e400e84ba82f301e4000903b0eda40f409a93212069025623a8f110e1e02520bbc0012076031406d9035210640f20b8c0d70e01054e379806c822f1f4c4b6410b8002074481d4087800240ec07d8087000240ec08581170c563f3c1ec901b12da09ec45c9032828b22e481e411780ca06b400081172075046682f8154822f058c51392870289042e0d68001011e40ea021c5eb0086480c0ab40e5879a3f3a060c78b11620532047c4b32089000606080010a62398c08b808f0232411c072904502a6023434985d100d9039608b80c1000214c473180e5207a0a4c819896d247e042c7a84153818200042988e63022e023c072903d052640cc2919035007a1cc428b903700ca1d640b48a51149e4834943815d02aa1544317806d03c23f3a08cc0c1000214c473180e5207a0a4c4669032822f000406080b70a62398c072903d052640cc4b680150d261bc42ea806d208e118c0db88031f9e0a7c820400181821a4400040f18b364102000c0c1000240dc28f8e630016039481e896d052640cc08b800b019a03c409d88cd107d000608c90350016030407284c5003605c400180011e0a1a5c11b400181ca40f42ac8153019a03c4000415381ca40f464489e1250e1d64060901b00e2054a0b8c681018105b6943814882330304072903d0a56398c08c829320650466060852b1cc60394005868b119a411c04588410afe3c1408d8014822f3d4408780148183039481e811902e240d4060800b01ea037481b91c11cc5030608c869502e240d40b685750aee07f478285730232039481e8117206e03f473181e903ca4c6c8198f75040e410c1ce80c106e609b208bc16d02e240d42bb8f0502ee045c731417782e2183c81a417182321a1408c80e5207a04f473180e9206e07a48198a3514c905b6072903d02da398c0b8903501d240dc08c81e9206601e49d1877b14c905ce51a83e082e304640b68e630d1e3c420b6c11901ca40f407e813d01ba40dc81a800b02da1a14164416d8c1217fc25f4119814e03944b680e5207a029c73180dd001604f481a80fd206e0b6c51a8fcf04d618242b9806d0c8605b2072c119206e05c4731853502e605dc00580e5206a034402686890cea45cc001417782e605dc0bc85c700d905e60b88e63119e40cc29a81b9038a3f3c9568f7482ef1a540b9c8c9208e00bc04540c1a0663dd4821839d06e60cdc060801482e305cc0b8800b023240dc29780eb206a009c7828117822e00520b9c1710016046481b852f01d640d40138f0513923dd454381c303f2045c34a8b9482e3046481b80f70d2205c20b3c9cb02cd05c6092801482db06c47ba41198a3a04640b68e6302e205cc0058127206a1d0433e8687091e005c9b5417382e2173c08c41718a3a1db4461811920ca42020b6c1190cfa0c0a08cc4c11f9e1db446488cf116e230c8239033208a410c045808d0756211408c9041000e0f840428fda82330234045875d11ea4bec44283d315060f84551808505ca10b49d1831d07f204620a8c0e300f640f40649034828f07440dd8e5e827f3b2c2ad8e2e822704940898e3480ef1dcc84540379302101c00a921d081e00dc1ac87fb000d)))) (q (q (ReplayFast.packedGroup 6 0x49c8044043a012402c0758e5c804f041c09e8ed0801f3b1409e9180800b06b42da8f11000a003c17e81ad038a01541138088801f06b40ba816f21e63c441f1870f000a003c013802f00d1009e04d8027060e3b52013c043036203f4013880b202246bc9e2919c804f46b48cc93c5201d003e0028f1105fa43cc2f2816f03860112002cf110bca011c00281ad001e009c0e38ed70dde0632013c6f1038e3b5a002c3e30e9606b400780050de243cc37788e8800b011c78882fd21e606b400785cf0b6a01a402780050b26165457087fd013900160d68f1101de0bf42f28027044e071c00280890902031a027c90d101601642cb8ae0808f06b404885b4808b04fc7704043839601ec07181011f6a17947e1403d91ea36c2019c0eb1d59001e00a8007053a00cc00980090c6600cc01e8105082500f690e822907460a1c019829b003a0e4c0b582f2800f005400380a90825001e019829b0746001c046833d002609b400a80bf050e02bc00e8392807749ec4694033805e00ca01bc019288500ce2d08014800300cc000802f00da00540a6892f0aae0d6a000c06d0da2032c0178033027600540a6892f0a8e155c184806d0912066c0004033892601b2000c33904860002015c5b125e600ca014cee5026a3ae2013cedf1dce03e47634011832205ca005c00b01f2039c8c7400ba36a03a48c640058246047471640039d8a3b740738eb88003000c731800520660004149903c8003001481980031cc600447e78061000240ec0df8029208a296425983ab206e009c0b185130a32289c51890350016132c4b0803d04f604b40c4809720363dd4095811b021e02147828f51009e0daa013c0012076000c73180111f9e06fc0149045096640dc0029033020201ec0059035004e16547828f51020638ec0138a35264600fc2f28587002900a600290330006398c000903b04f6406c01480fb24ae40da014c0012076000c73180111f9e06fc3c588ab1162410c8238043011640d42899037010e054a002c0010006398c81d800501c640f403d9035005240dc01782cc800b00447e780031cc600a481b8001207606fc0158003005240dc0088fcf0002001408b8a58800b000c73180051eea00a481b80111f9e000481d81bf02c6289c265803b1fb1001601490370006398c0088fcf000240ec0df8037207a038c002850f206a00f4398827f203602143bd804514b2058c514920d02ba1544580806c808b00dc81e80012076000c73180111f9e06fc014903701c600142879035008622bc8214005800600dc01490370016045c0018e63000240ec01b903d01c600a481b80111f9e06fc52c8163144e28c42658961000900ee1d18110800b000c7318001207640f40718061037e049404b896d000a02149d680a5074629640c44037800240ec0018e63006e040403d8151001640d43a080570ad618149b54037805240dc0018e6300223f3c000903b037e00ae2899035008647ca014c0031cc600447e78061000240ec0df80fb0c5612cc0b19045144e4a1c0aa8759028900460018e63000240ec01481d5002240ca014c0031cc600ec81b8087000240ec014903500f614e401b903d096601b482285d1018202da008c0031cc600ec81b8065000240ec014903500f600dc81e830f20361d9c022815513e200ac0084045807640dc01b903d000240ec31480ec8077000481d80031cc60744000903b0006398c014903500f600dc81e8519001600f40228f050ab2046c023803b012d011e000903b0006398c014903500f600dc81e851900160114782811b0eda017c0318f51203648f400a847f242e065c0364045800240ec0018e63005240d403d8037207a1464005803d008a011c0ab8a29241a05842a881250006398c01e8001207601ec04b805f00c63d4480d8abd061e0282023c0031cc600f4000903b00f617b47ba8abd1ea2044c02f8096808b000481d80031cc600a481a807b006e40f428c800b12be48cc0ab85ed1eea2af408992e1002900ee0b3895c805300dc81e80031cc6000481d803b008a144c0149036808b000c73180012076040407d8093001640dc16685cf002900ee01b903d0006398c000903b0076040407d800b206e15cc2bb857514d20b3201dc037207a000c7318513206e00ec80d827b206603b40018e63000240ec0e884b2807700dc81e8513206e000c7318001207600ac1ec808e806f000c731800120761df44b6829307b200ac819904507f612cc81b402b8006042c7314029810e074403640038006000481d80e5000606b4014804d2599000e02280290a2a40dc296903d0eb2000c000903b02c605b4513402980ba3c14023800300a2002c022803b146601cc11b8037005202d4355848a805302cc014802a8077000c0288045002a00ec067925d0d920764255405da06a000c028800b008a000481d811f0ab2005401d948f0b76033c92e89430d9230a496c8bbb0bd63044821821d11524c040364011a466058a001c0510c46000c039805d206600dc957800100a20174819806f1f9e004480d86230006019c03890370ec203c2038c0510c46000c0058045206a01c47828067206e14842cd81712079019e02e8067206501c602e9033006e01443118237000501be0228001207618ac81b8521207a145481a805d20662964134901b0eb60144311800b0006) (ReplayFast.packedGroup 6 0x264c389801f05ba15f200fc0810a96007c210841525ae05d2014c02b004a00a2015c025015e232403a85e48053119c0028214802f02a40578025059200ac00b8993005100ae05480af004a0b2404084bb1e1a1c6c38780bf0bf20482013c441012a44da00cc041001e01540e78e4b1c8603a4722400b80f6002c8a980dd22ad002e07e80f722c9001605480af003200144668091000a002646380d6800b02bc00c8027015e01fc02c8077003200bc01a8a891fe600140688008800b01b49168005001601ac0e78fa880130064544802f015e00d402c807f00ee01a4025802b019a0ef423380091025016603f80af0032016401780351512027446680a101b201a6036801300d201c204ec0af00320164073859c8123184400e4035821a035408a84450069020e359861301a6234a035c00b022e03747de40598e4a0b2405f88130e3d014e9f8802e8063043c680402f815200bc00c80af00fe06cc25e8993005500be00c80af004f014c17e936b0e26204c2be4019a54e02bc00d872510260264017801900fe00c403640198036190400c801b146a39e4765827d008d006600d8641146a01dc76783c712160064845870f00b202bc0f0806d119a231c76a802711ea01ac20280b9051609e40da8e2a80d73ac40418641287a4ecc03580e10be238ac0fc8d00808b0414022813d01ba401a03dce9f1d3a03d4751407581020072038c10b1d3d01a60e181cf1f49013e046822f00ae18342bb856b04921acc389804f026602ac25440678e82026c1f14051811a1acc0898b710e260f8a027c0570266477c982400f811a020c00784bf035a01c201bc8c9003900a6015809900a64dac389870f02f612a2007c08d0e4a163404d86b300da02cc409400d80da06e40e98f71004a01b40e781b9014e38e2005c04f1c8d000e7ee800b00060424014800d001e03a407e8eb8805300dc76280dd23350036057808f007e00340148ec5235202440e1880b08c63f0404e822e805300fc006810d01be023c07e8ef31c6639bc40582b10052015c7288ff3035e07e472f829d00a21d4c002405180ae02342b5809d0d6618f4034811108561d8a014c09b0979002e00181ad236a468c7ee8ee501d603dc8c791b1011a06dc0e190151f8e03543068057025e037c8ef4003835a195407f80030052014403a91a301e6002c03391b080eb195407c813501b646048cd8067809a3f7c04f80750ca2021c05d405180a23b1407c8ee480a303ec07191a2805303fc0148103016900a60e881ad014e019c00180510052029492094048053000c0148643038e3942033c003035a029c0288081006200a42b586b30c8a051a028c0512362038c769405181b6040477240038caa019c0d680a7006201ec76e8eb9018a3b4c0018edd028e1db4043805080f7000c96485e50192005c5968a2e8007046c07f8fdd00f603ec00185e5019e060203dcec5039601ec7e080c92301046e0d6811b014e3b7208dd1a101d6463406481c31f8904663b480b1103d045e07e80f51c8d044e0528b6482231804309410f99f6220466e410b838a391a082ce5b1cae041c72e40279dc6009c75b4071826e041202ec05d00e1042676e91b501fa4682082c595248231e205ccfff043a089c5e24093810e024a017c02f0025001e05c80068133026400341038772001a078c59f000d03be0c5800681db0cb400340e78922001a058c0b1000d03962b3800681b32b3c003404b8096001a06bd081000d03461778006819f21e400340c78c06001a061d2bb000d0306a048006817f45c400340bd9306001a05bd2ff000d02ce3448006815f1a1c00340ab8cfe001a054c67d000d02963618006814324dc003409d8ba6001a04dc5c7000d025e4968006812b24ec00340938dee001a047c6f1000d0236377800681171b2400340878d8e001a040c6c5000d01fe34a800680cf5154003405980b2019c76981071dc9019e09e8127236101668c78eb901ba462201bc0f501fa3b4a015c587000d009634880068043173c003401d8df2001a00ac02b0b61004e02c808100e100264489410800f005401785a1006e172c09d8037000e11bc10c87cd029a019c1eb8013003a057c3554007806e019c1eb813b0042004c1b6802506fe01fc00381f3001205340848219003a021c35585b327d60d9414b86d10a8e04e4a0b4087827600dc010844b029a086403383d7002600941bf807f000e022c00e86ab0b821b6c54c87d912ee1e7c93a83ad091a02f4061851106c9004e0098037029a24bc17c403788e200dc06c8221000d009610d80070712086c0038227003a04ec045806703f6056c012408583723a7a040c09b00b2118a03ec1cf1cad01c600a807107723042038c015010201f42338071180501f600a8793043a2eea038c0150d8e01c46188471005e079c496860708c630a405a8911277501c60388bbb002a0b5c03e407186e20052037d3d114f5018e74e8ea301d2018a019d16100664542033c0190155008601082a2803312d400c402b87f200aa032ce9b03863e82031ce9b228a03f48a54061a2163a1c07e911080330e2400a807f0031017e0748e5880bb086c1138ce480b304a4098822280ab39047d180eb1f410146920908a809f392c07a8e44808f013c0238127020e3a8a027d1471d3e04f48b240479d3603748a54045a01a)) (q (ReplayFast.packedGroup 5 0x1400388c9018d001e002800b004a02bc006801b00220114003800e80231c944098098801f01fc000400d801a01e400280730095003603f8025269e0014040800b24fd00160438004800f06e40234005800a003400c800f006e00440128005001601fc0368007008e06f4009808480230094054800d000a01fc05781650e36084c090850b22e5003e05080b6800b0094006800f09820012003c011000e0094054800d146a22dc1f08a2f060601fc0368027015e022c04693d1155e00540e440078022232400e800d004a02a4181807f00da01042c680210f3a001a008c00d00fe01b4005802500220114020808d011e02a4057858d097e001c0998a91007500460068011003316541094011804a003405480791e1a00440c88019146a007c7fe81072001007e4858025015e025c00f8029020e3fbc80a9013075223d46ca805b1b2500a6806827d1fd5007e8088107202d006601280a9001a28d40058ff91fce006413e9008803302a403f806d060601f2006c0ef003201fc036800b004a00a400f802f005a00340158ffa801b01b40e2800c805f010c01781cf00be395a017cffb01fa3952014c027015202d403f806d035e06e40db8029116e00bc019862f005a3e8a019c02d1f6100be74e862f1d5500a603f806d036e06e40d7800b004a00a40168062805300a47d1402d804a01fc057942100de012401180ec80573fe4074900080533ea40748fa0803303bc03f8019015202bc00f80290b222a340658664803f00644618016803303bc00f8027011e01fc036800b004a02bc00c88c3116e00ac0e281cf1ca6390c728847701ae37ec08c805d1216393402d803c805703bc00f807f00da00940058019118600e40478033004e015445b808d015e01940e185f10056163c35980a301ad00ae755890b1d4e23d461b82271b61006600c81c3038a018a014c08d011e02a40578082803f01fc01280a6802f01fc05780cb018205d200ac5a7026206aa005c00b011a023c01280a9015e00542338215042e005c00f856b0105007e2c88050802f00940578066802b002c01280af00ce01fc012800b003e013c05780df1fe600fc00b810d004e02a400a80290366085402085af01e201b2014c00b011a023c01280a900fe02bc9b591d7097a234c2b5840328da4d4401683a4802b085c10993ef130a109c2d781b304a20cac1a8801500c1007e026841680170094015800b00a64d42005c0af00fe02a4012801f005200ac00b810d004e00bc02681b3001608542138421072e0052017c0af00fe02a40128029002e4dac25e80d101ca02042b78af908d64b6c06c401f821a015c0a5864326d6) (q (ReplayFast.packedGroup 3 0x400288c7004a02a40018023097602f49a280d6800700940468001015e02a425f8e9309b602c405780a9011a000404d8005097e12a439087130042231c3e380d68003009403f80a7000202bc012803f00120012000c005118e030403f8001000e001446388bb119e0094054807f015e000c0068563001e10042338215079200440058f911f7e09fc72240118112089c2da400f816a003c008800b0286004c1138cef1102335a009cbc511022ed2005c00b01d603f47db401180223efc722813d1f6500460e18ec30be23aba007c0ad043600c2006c005118e030a005ce4b01d2390a003c005118e005a002c0050136) (ReplayFast.packedGroup 0 0x12e024c07780210136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35913 : (runProg 6 (evenMask 217) (s35913,get4 s35913 0) p35913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h72 h79 h80 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2844,Z7347,(R u1 Z3 1)⟩,⟨Z714,Z3675,Z714,Z714⟩,⟨(R u124 Z1443 124),(R Z4839 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2165,Z6489,Z2165,Z2165⟩⟩,⟨⟨(R u65 Z128 65),Z3018,Z7541,(R u65 Z128 65)⟩,⟨(R u20 Z1000 20),Z3852,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1650,Z4991,Z1650,Z1650⟩,⟨(R u124 Z2276 124),Z6814,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3242,Z7627,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1180,Z4117,Z1180,Z1180⟩,⟨Z1834,Z5177,Z1834,Z1834⟩,⟨(R u49 Z2492 49),Z6920,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z528,Z3424,Z7739,Z528⟩,⟨Z1335,Z4674,Z1335,Z1335⟩,⟨Z1971,Z5657,Z1971,Z1971⟩,⟨(R Z2649 u60 60),Z7209,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2868,Z7492,(R u65 Z24 65)⟩,⟨(R u16 Z791 16),Z3721,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1484 93),(R Z4862 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2188,Z6714,Z2188,Z2188⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3038,Z7558,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1077 93),Z3886,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z5024,Z1723,Z1723⟩,⟨(R u45 Z2301 45),Z6832,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z369,(R u124 Z3295 124),Z7646,Z369⟩,⟨(R u20 Z1202 20),Z4172,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1854,Z5463,Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z6971,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3528,Z7780,(R u79 Z550 79)⟩,⟨Z1359,(R Z4741 u72 72),Z1359,Z1359⟩,⟨(R (R u103 Z2027 103) u111 111),Z5713,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2744,Z7238,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2892,Z7508,(R u1 Z42 1)⟩,⟨Z883,Z3762,Z883,Z883⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z4897 u72 72),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2224,Z6753,Z2224,Z2224⟩⟩,⟨⟨Z261,(R u124 Z3091 124),Z7577,Z261⟩,⟨Z1125,(R Z4010 u72 72),Z1125,Z1125⟩,⟨Z1762,Z5103,Z1762,Z1762⟩,⟨(R u45 Z2338 45),Z6852,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z471,Z3319,Z7685,Z471⟩,⟨(R u20 Z1218 20),Z4467,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1870,Z5537,Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z7001,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z575,Z3577,Z7848,Z575⟩,⟨Z1388,(R Z4763 u72 72),Z1388,Z1388⟩,⟨(R Z2053 u39 39),Z5769,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z2778 126),Z7263,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2970 u60 60),Z7524,(R u1 Z90 1)⟩,⟨Z982,Z3820,Z982,Z982⟩,⟨(R u93 (R u79 Z1582 79) 93),Z4960,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2251,Z6793,Z2251,Z2251⟩⟩,⟨⟨(R Z295 u72 72),(R u126 Z3195 126),Z7594,(R Z295 u72 72)⟩,⟨Z1147,Z4062,Z1147,Z1147⟩,⟨Z1818,Z5134,Z1818,Z1818⟩,⟨(R u16 Z2448 16),Z6869,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z497,Z3359,Z7704,Z497⟩,⟨(R u93 Z1281 93),Z4538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z5601,Z1946,Z1946⟩,⟨(R u49 Z2588 49),Z7091,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z601,Z3632,Z601,Z601⟩,⟨Z1410,(R Z4815 u72 72),Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z6045,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7318,Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2850,Z7356,(R u1 Z9 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z3690,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1451,(R Z4844 u72 72),Z1451,Z1451⟩,⟨Z2173,Z6537,Z2173,Z2173⟩⟩,⟨⟨(R u20 Z147 20),(R Z3023 u60 60),Z7545,(R u20 Z147 20)⟩,⟨(R u20 Z1004 20),Z3856,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1656 u80 80),Z5001,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2281,Z6819,Z2281,Z2281⟩⟩,⟨⟨Z357,(R (R Z3261 u111 111) u125 125),Z7633,Z357⟩,⟨Z1186,Z4145,Z1186,Z1186⟩,⟨Z1838,Z5189,Z1838,Z1838⟩,⟨(R u49 Z2499 49),Z6949,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z536,Z3452,Z7746,Z536⟩,⟨Z1344,Z4695,Z1344,Z1344⟩,⟨Z1975,Z5663,Z1975,Z1975⟩,⟨(R u124 Z2668 124),Z7214,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2872,Z7496,(R u65 Z28 65)⟩,⟨(R u16 Z795 16),Z3726,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1490 93),(R Z4869 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2197,Z6720,Z2197,Z2197⟩⟩,⟨⟨Z194,(R u124 Z3079 124),Z7562,Z194⟩,⟨Z1095,(R Z3976 u72 72),Z1095,Z1095⟩,⟨Z1735,Z5043,Z1735,Z1735⟩,⟨(R u45 Z2310 45),Z6836,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z376,Z3300,Z7659,Z376⟩,⟨(R u20 Z1206 20),Z4351,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1858,Z5494,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6976,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3534,Z7796,(R u79 Z557 79)⟩,⟨Z1369,(R Z4746 u72 72),Z1369,Z1369⟩,⟨Z2041,Z5721,Z2041,Z2041⟩,⟨(R u126 Z2762 126),Z7242,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2921 113),Z7512,(R u65 Z63 65)⟩,⟨Z927,Z3769,Z927,Z927⟩,⟨(R u93 Z1534 93),Z4908,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2235,Z6757,Z2235,Z2235⟩⟩,⟨⟨Z268,(R u124 Z3095 124),Z7581,Z268⟩,⟨Z1133,(R Z4022 u72 72),Z1133,Z1133⟩,⟨(R Z1787 u39 39),Z5110,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2359 109),Z6856,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z479,Z3325,Z7690,Z479⟩,⟨Z1229,Z4494,Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z5546,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z7029,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,⟨Z1394,(R Z4800 u72 72),Z1394,Z1394⟩,⟨(R u103 Z2059 103),Z5782,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z2978 126),Z7529,(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z3825,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1592 93),Z4968,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2260,Z6798,Z2260,Z2260⟩⟩,⟨⟨(R Z299 u72 72),(R u126 (R Z3205 u125 125) 126),Z7603,(R Z299 u72 72)⟩,⟨Z1158,Z4079,Z1158,Z1158⟩,⟨Z1822,Z5142,Z1822,Z1822⟩,⟨(R u16 Z2454 16),Z6874,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z501,Z3376,Z7713,Z501⟩,⟨(R u93 Z1293 93),Z4570,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,Z5607,Z1950,Z1950⟩,⟨(R u113 Z2602 113),Z7125,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z611,Z3639,Z611,Z611⟩,⟨(R u20 Z1415 20),(R Z4821 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2138,Z6071,Z2138,Z2138⟩,⟨(R u103 Z2821 103),Z7323,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2857,Z7376,(R u1 Z15 1)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z3707,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1460 u84 84),(R Z4850 u72 72),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2179,Z6569,Z2179,Z2179⟩⟩,⟨⟨Z159,(R u124 Z3029 124),Z7549,Z159⟩,⟨(R u20 Z1008 20),Z3868,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5006,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2285 124),Z6823,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3273,Z7637,(R u16 Z361 16)⟩,⟨Z1192,Z4150,Z1192,Z1192⟩,⟨Z1846,Z5427,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z6953,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z541,Z3469,Z7761,Z541⟩,⟨Z1349,Z4708,Z1349,Z1349⟩,⟨(R u103 Z2007 103),Z5671,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z7218,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2881,Z7500,(R u65 Z32 65)⟩,⟨(R u16 (R Z802 u15 15) 16),Z3732,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1502 29),(R Z4875 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2210,Z6726,Z2210,Z2210⟩⟩,⟨⟨Z218,(R u124 Z3083 124),Z7569,Z218⟩,⟨Z1114,(R Z3990 u72 72),Z1114,Z1114⟩,⟨Z1751,Z5088,Z1751,Z1751⟩,⟨(R u109 Z2322 109),Z6840,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z440 65),(R u126 Z3304 126),Z7669,(R u65 Z440 65)⟩,⟨Z1210,Z4402,Z1210,Z1210⟩,⟨Z1862,Z5510,Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6982,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z567,Z3563,Z7806,Z567⟩,⟨Z1377,(R Z4754 u72 72),Z1377,Z1377⟩,⟨Z2045,Z5737,Z2045,Z2045⟩,⟨(R u126 Z2769 126),Z7246,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2934 113),Z7516,(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z3794,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),Z4912,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2240 u111 111),Z6762,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z281,(R u124 Z3099 124),Z7585,Z281⟩,⟨Z1137,(R Z4031 u72 72),Z1137,Z1137⟩,⟨(R u103 Z1796 103),Z5118,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6860,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z483,Z3333,Z7696,Z483⟩,⟨(R (R Z1248 u72 72) u84 84),Z4518,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨Z2574,Z7083,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z583 16),Z3595,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1401,(R Z4804 u72 72),Z1401,Z1401⟩,⟨Z2067,Z5838,Z2067,Z2067⟩,⟨Z2805,Z7309,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R u124 Z2985 124) 126),Z7533,(R u1 Z104 1)⟩,⟨(R u20 Z992 20),Z3830,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1606,Z4979,Z1606,Z1606⟩,⟨(R Z2267 u60 60),Z6806,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R u126 (R Z3209 u125 125) 126),Z7611,(R (R Z322 u15 15) u39 39)⟩,⟨Z1169,Z4094,Z1169,Z1169⟩,⟨Z1826,Z5148,Z1826,Z1826⟩,⟨Z2478,Z6881,Z2478,Z2478⟩⟩,⟨⟨Z506,Z3385,Z7725,Z506⟩,⟨Z1321,Z4602,Z1321,Z1321⟩,⟨Z1960,Z5618,Z1960,Z1960⟩,⟨(R u113 Z2612 113),Z7181,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3647,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u20 Z1421 20),(R Z4827 u72 72),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2156,Z6205,Z2156,Z2156⟩,⟨(R u103 Z2829 103),Z7330,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2863,Z7390,(R u65 Z20 65)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3713,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1474 29),(R Z4855 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2184,Z6597,Z2184,Z2184⟩⟩,⟨⟨Z176,(R u124 Z3033 124),Z7553,Z176⟩,⟨(R u29 Z1044 29),Z3882,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5014,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2290,Z6828,Z2290,Z2290⟩⟩,⟨⟨Z365,(R u126 (R u124 Z3291 124) 126),Z7641,Z365⟩,⟨Z1198,Z4167,Z1198,Z1198⟩,⟨Z1850,Z5444,Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z6962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3505,Z7771,(R u79 Z545 79)⟩,⟨Z1355,(R Z4737 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2016 103),Z5698,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2719 113),Z7225,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2887,Z7504,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3739,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R Z4889 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2215,Z6748,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z3087 124),Z7573,(R u65 Z232 65)⟩,⟨Z1120,(R Z4006 u72 72),Z1120,Z1120⟩,⟨Z1756,Z5095,Z1756,Z1756⟩,⟨(R u45 Z2331 45),Z6846,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z452 65),(R u124 Z3308 124),Z7680,(R u65 Z452 65)⟩,⟨(R u20 Z1214 20),Z4447,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1866,Z5522,Z1866,Z1866⟩,⟨(R u49 Z2531 49),Z6990,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3569,Z7830,(R u16 Z571 16)⟩,⟨Z1383,(R Z4758 u72 72),Z1383,Z1383⟩,⟨Z2049,Z5743,Z2049,Z2049⟩,⟨Z2773,Z7255,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2956,Z7520,(R u65 Z71 65)⟩,⟨(R u20 Z941 20),Z3800,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1566 29),Z4917,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2244,Z6770,Z2244,Z2244⟩⟩,⟨⟨Z291,(R u124 Z3103 124),Z7589,Z291⟩,⟨Z1143,(R Z4047 u72 72),Z1143,Z1143⟩,⟨(R u103 Z1809 103),Z5128,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u45 Z2385 45),Z6865,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z489,Z3351,Z7700,Z489⟩,⟨(R (R Z1252 u72 72) u84 84),Z4531,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨(R u49 Z2578 49),Z7087,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z594,Z3615,Z594,Z594⟩,⟨Z1406,(R Z4809 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2084 45),Z5865,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2812 u39 39),Z7313,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z2989 126),Z7537,(R u65 Z118 65)⟩,⟨(R u20 Z996 20),Z3847,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1628,Z4985,Z1628,Z1628⟩,⟨Z2272,Z6810,Z2272,Z2272⟩⟩,⟨⟨(R u103 Z342 103),Z3233,Z7615,(R u103 Z342 103)⟩,⟨Z1173,Z4102,Z1173,Z1173⟩,⟨Z1830,Z5161,Z1830,Z1830⟩,⟨(R (R Z2485 u80 80) u111 111),Z6903,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z510,Z3413,Z7730,Z510⟩,⟨Z1329,Z4654,Z1329,Z1329⟩,⟨Z1966,Z5643,Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z7205,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z682 16),Z3656,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u20 Z1430 20),(R Z4833 u72 72),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2160,Z6365,Z2160,Z2160⟩,⟨Z2835,Z7343,Z2835,Z2835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2845,Z7351,(R u1 Z4 1)⟩,⟨Z715,Z3677,Z715,Z715⟩,⟨Z1445,(R Z4840 u72 72),Z1445,Z1445⟩,⟨Z2170,Z6491,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z129 65),(R Z3020 u60 60),Z7542,(R u65 Z129 65)⟩,⟨(R u20 Z1001 20),Z3853,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1653 u80 80),Z4992,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2277,Z6815,Z2277,Z2277⟩⟩,⟨⟨Z354,(R (R Z3258 u111 111) u125 125),Z7628,Z354⟩,⟨Z1181,Z4119,Z1181,Z1181⟩,⟨Z1835,Z5178,Z1835,Z1835⟩,⟨(R u49 Z2493 49),Z6946,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z532,Z3427,Z7740,Z532⟩,⟨Z1336,Z4675,Z1336,Z1336⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨(R u124 Z2659 124),Z7210,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2869,Z7493,(R u65 Z25 65)⟩,⟨(R u16 Z792 16),Z3722,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1485 93),(R Z4863 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2189,Z6717,Z2189,Z2189⟩⟩,⟨⟨(R Z191 u84 84),Z3042,Z7559,(R Z191 u84 84)⟩,⟨(R u93 Z1082 93),Z3889,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1729,Z5025,Z1729,Z1729⟩,⟨(R u45 Z2303 45),Z6833,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u16 Z370 16),(R u124 Z3296 124),Z7653,(R u16 Z370 16)⟩,⟨Z1203,Z4187,Z1203,Z1203⟩,⟨Z1855,Z5466,Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z6972,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3530,Z7785,(R u79 Z551 79)⟩,⟨Z1360,(R Z4742 u72 72),Z1360,Z1360⟩,⟨(R (R u103 Z2028 103) u111 111),Z5718,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2750,Z7239,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2893,Z7509,(R u1 Z44 1)⟩,⟨(R u20 Z894 20),Z3763,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1531 93),(R Z4900 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2229,Z6754,Z2229,Z2229⟩⟩,⟨⟨Z262,(R u124 Z3092 124),Z7578,Z262⟩,⟨Z1127,(R Z4011 u72 72),Z1127,Z1127⟩,⟨Z1763,Z5104,Z1763,Z1763⟩,⟨(R u109 Z2356 109),Z6853,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z472,Z3320,Z7687,Z472⟩,⟨(R u20 Z1219 20),Z4470,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z7015,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3578,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1389,(R Z4764 u72 72),Z1389,Z1389⟩,⟨(R Z2055 u39 39),Z5773,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2779,Z7266,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R u124 Z2973 124) 126),Z7525,(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z3822,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1583 93),Z4961,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2253,Z6794,Z2253,Z2253⟩⟩,⟨⟨(R Z296 u72 72),(R u126 Z3199 126),Z7597,(R Z296 u72 72)⟩,⟨Z1148,Z4067,Z1148,Z1148⟩,⟨Z1819,Z5138,Z1819,Z1819⟩,⟨(R u16 Z2451 16),Z6871,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z498,Z3366,Z7705,Z498⟩,⟨(R u93 Z1286 93),Z4539,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5602,Z1947,Z1947⟩,⟨(R u49 Z2589 49),Z7093,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z605,Z3633,Z605,Z605⟩,⟨Z1411,(R Z4817 u72 72),Z1411,Z1411⟩,⟨(R u109 Z2122 109),Z6047,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z7320,Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2851,Z7364,(R u1 Z11 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z3691,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u124 Z1452 124),(R Z4845 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2176,Z6541,Z2176,Z2176⟩⟩,⟨⟨(R u20 Z151 20),(R Z3024 u60 60),Z7546,(R u20 Z151 20)⟩,⟨(R u20 Z1005 20),Z3857,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1657 u80 80),Z5002,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 Z2282 124),Z6820,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z3263 u111 111) u125 125),Z7634,(R u16 Z358 16)⟩,⟨Z1187,Z4146,Z1187,Z1187⟩,⟨Z1839,Z5420,Z1839,Z1839⟩,⟨(R u49 Z2500 49),Z6950,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z537 u15 15),Z3454,Z7748,(R Z537 u15 15)⟩,⟨Z1345,Z4696,Z1345,Z1345⟩,⟨Z1976,Z5665,Z1976,Z1976⟩,⟨(R u124 Z2671 124),Z7215,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2873,Z7497,(R u65 Z29 65)⟩,⟨(R u16 Z796 16),Z3727,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),(R Z4870 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3080 124),Z7564,(R u1 Z195 1)⟩,⟨Z1101,(R Z3978 u72 72),Z1101,Z1101⟩,⟨Z1736,Z5047,Z1736,Z1736⟩,⟨(R u45 Z2312 45),Z6837,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z406,(R u126 (R u124 Z3301 124) 126),Z7661,Z406⟩,⟨(R u20 Z1207 20),Z4352,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1859,Z5499,Z1859,Z1859⟩,⟨Z2522,Z6977,Z2522,Z2522⟩⟩,⟨⟨Z562,Z3536,Z7797,Z562⟩,⟨Z1370,(R Z4747 u72 72),Z1370,Z1370⟩,⟨Z2042,Z5724,Z2042,Z2042⟩,⟨Z2763,Z7243,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2927 113),Z7513,(R u65 Z64 65)⟩,⟨Z928,Z3771,Z928,Z928⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4909,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2236 u111 111),Z6758,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z269,(R u124 Z3096 124),Z7582,Z269⟩,⟨Z1134,(R Z4023 u72 72),Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5111,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2360 109),Z6857,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z480,Z3326,Z7691,Z480⟩,⟨Z1231,Z4495,Z1231,Z1231⟩,⟨(R u109 Z1906 109),Z5550,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),Z7039,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨Z1395,(R Z4801 u72 72),Z1395,Z1395⟩,⟨(R u103 Z2061 103),Z5785,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2789,Z7290,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z2979 126),Z7530,(R u1 Z101 1)⟩,⟨Z988,Z3826,Z988,Z988⟩,⟨(R u93 (R u79 Z1593 79) 93),Z4969,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2263 u60 60),Z6799,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z300,(R u126 (R Z3206 u125 125) 126),Z7605,Z300⟩,⟨Z1160,Z4082,Z1160,Z1160⟩,⟨Z1823,Z5143,Z1823,Z1823⟩,⟨(R u16 Z2455 16),Z6876,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z502,Z3380,Z7714,Z502⟩,⟨Z1304,Z4587,Z1304,Z1304⟩,⟨Z1951,Z5610,Z1951,Z1951⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3642,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1416,(R Z4822 u72 72),Z1416,Z1416⟩,⟨Z2150,Z6073,Z2150,Z2150⟩,⟨Z2822,Z7324,Z2822,Z2822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2858,Z7384,(R u1 Z16 1)⟩,⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z3708,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1469 29),(R Z4852 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2180,Z6573,Z2180,Z2180⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z3030 124),Z7550,(R u20 Z160 20)⟩,⟨(R u20 Z1009 20),Z3875,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5007,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2286,Z6825,Z2286,Z2286⟩⟩,⟨⟨(R u16 Z362 16),Z3274,Z7638,(R u16 Z362 16)⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,⟨Z1847,Z5432,Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z6956,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z542,Z3471,Z7763,Z542⟩,⟨Z1350,Z4718,Z1350,Z1350⟩,⟨(R u103 Z2009 103),Z5679,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2708 113),Z7219,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2882,Z7501,(R u65 Z34 65)⟩,⟨(R u16 Z803 16),Z3733,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1503 29),(R Z4884 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2211,Z6729,Z2211,Z2211⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3084 124),Z7570,(R u65 Z221 65)⟩,⟨Z1116,(R Z3994 u72 72),Z1116,Z1116⟩,⟨Z1753,Z5090,Z1753,Z1753⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6841,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R u126 Z3305 126),Z7671,(R u65 Z441 65)⟩,⟨Z1211,Z4404,Z1211,Z1211⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6983,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z568,Z3564,Z7810,Z568⟩,⟨Z1380,(R Z4755 u72 72),Z1380,Z1380⟩,⟨Z2046,Z5738,Z2046,Z2046⟩,⟨Z2770,Z7248,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2939 113),Z7517,(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z3795,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),Z4914,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2241 u111 111),Z6763,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z282,(R u124 Z3100 124),Z7586,Z282⟩,⟨Z1138,(R Z4032 u72 72),Z1138,Z1138⟩,⟨(R u103 Z1797 103),Z5122,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2364 109),Z6861,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z485,Z3335,Z7697,Z485⟩,⟨(R Z1249 u84 84),Z4519,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1925,Z5577,Z1925,Z1925⟩,⟨Z2575,Z7084,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z584 16),Z3596,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1402,(R Z4806 u72 72),Z1402,Z1402⟩,⟨Z2070,Z5853,Z2070,Z2070⟩,⟨(R Z2808 u39 39),Z7310,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z2986 124),Z7534,(R u65 Z115 65)⟩,⟨(R u20 Z993 20),Z3835,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1623 16),Z4980,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2268 u60 60),Z6807,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),Z3211,Z7612,(R Z323 u39 39)⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,⟨Z1827,Z5152,Z1827,Z1827⟩,⟨(R Z2482 u111 111),Z6883,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z507,Z3386,Z7726,Z507⟩,⟨Z1323,Z4603,Z1323,Z1323⟩,⟨Z1961,Z5620,Z1961,Z1961⟩,⟨(R u113 Z2613 113),Z7202,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3649,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1424 20),(R Z4829 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2157,Z6265,Z2157,Z2157⟩,⟨(R u103 Z2830 103),Z7332,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2864,Z7489,(R u65 Z21 65)⟩,⟨(R u16 Z788 16),Z3716,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1475 29),(R Z4858 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2185,Z6601,Z2185,Z2185⟩⟩,⟨⟨Z182,(R u124 Z3034 124),Z7554,Z182⟩,⟨(R u29 Z1056 29),Z3883,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5015,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2297 45),Z6829,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z366,(R u126 Z3292 126),Z7643,Z366⟩,⟨Z1199,Z4169,Z1199,Z1199⟩,⟨Z1851,Z5458,Z1851,Z1851⟩,⟨(R u113 Z2512 113),Z6964,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z546,Z3506,Z7774,Z546⟩,⟨Z1356,(R Z4738 u72 72),Z1356,Z1356⟩,⟨(R u103 Z2022 103),Z5701,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),Z7226,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2888,Z7505,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3756,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z4890 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2217,Z6750,Z2217,Z2217⟩⟩,⟨⟨(R Z244 u77 77),(R u124 Z3088 124),Z7574,(R Z244 u77 77)⟩,⟨Z1121,(R Z4007 u72 72),Z1121,Z1121⟩,⟨Z1759,Z5097,Z1759,Z1759⟩,⟨(R u45 Z2333 45),Z6848,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z455 u77 77),(R u124 Z3309 124),Z7682,(R Z455 u77 77)⟩,⟨Z1215,Z4450,Z1215,Z1215⟩,⟨Z1867,Z5527,Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6993,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z572 16),Z3572,Z7835,(R u16 Z572 16)⟩,⟨Z1384,(R Z4759 u72 72),Z1384,Z1384⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,⟨(R u126 Z2774 126),Z7256,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨Z87,Z2966,Z7521,Z87⟩,⟨Z962,Z3811,Z962,Z962⟩,⟨(R u29 Z1568 29),Z4920,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2246,Z6771,Z2246,Z2246⟩⟩,⟨⟨Z292,(R u124 Z3104 124),Z7590,Z292⟩,⟨Z1144,Z4050,Z1144,Z1144⟩,⟨(R u103 Z1810 103),Z5129,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u45 Z2394 45),Z6866,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z491,Z3352,Z7701,Z491⟩,⟨(R (R Z1253 u72 72) u84 84),Z4534,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨(R u49 Z2579 49),Z7088,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z595,Z3617,Z595,Z595⟩,⟨Z1407,(R Z4812 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2110 109),Z5989,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2813 u39 39),Z7314,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z2990 126),Z7538,(R u65 Z125 65)⟩,⟨(R u20 Z997 20),Z3848,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1637,Z4986,Z1637,Z1637⟩,⟨Z2273,Z6811,Z2273,Z2273⟩⟩,⟨⟨(R u79 Z343 79),Z3234,Z7616,(R u79 Z343 79)⟩,⟨Z1175,Z4103,Z1175,Z1175⟩,⟨Z1831,Z5172,Z1831,Z1831⟩,⟨(R (R Z2486 u80 80) u111 111),Z6906,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z511,Z3417,Z7733,Z511⟩,⟨Z1330,Z4655,Z1330,Z1330⟩,⟨Z1967,Z5646,Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z683 16),Z3671,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1436 u60 60),(R Z4834 u72 72),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2161,Z6367,Z2161,Z2161⟩,⟨Z2840,Z7344,Z2840,Z2840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2846,Z7353,(R u1 Z5 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z3679,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u124 Z1446 124),(R Z4842 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2171,Z6497,Z2171,Z2171⟩⟩,⟨⟨(R u65 Z130 65),(R Z3021 u60 60),Z7543,(R u65 Z130 65)⟩,⟨(R u20 Z1002 20),Z3854,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1654,Z4997,Z1654,Z1654⟩,⟨(R u124 Z2278 124),Z6816,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u16 Z355 16),(R Z3259 u125 125),Z7629,(R u16 Z355 16)⟩,⟨Z1182,Z4130,Z1182,Z1182⟩,⟨Z1836,Z5183,Z1836,Z1836⟩,⟨(R u49 Z2496 49),Z6947,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3430,Z7742,(R Z533 u15 15)⟩,⟨Z1341,Z4691,Z1341,Z1341⟩,⟨Z1973,Z5659,Z1973,Z1973⟩,⟨(R u124 Z2662 124),Z7212,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2870,Z7494,(R u65 Z26 65)⟩,⟨(R u16 Z793 16),Z3724,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1486 93),(R Z4864 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2193,Z6718,Z2193,Z2193⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3043,Z7560,(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1083 93),(R Z3974 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1730,Z5037,Z1730,Z1730⟩,⟨(R u45 Z2305 45),Z6834,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u16 Z371 16),(R u124 Z3297 124),Z7654,(R u16 Z371 16)⟩,⟨Z1204,Z4326,Z1204,Z1204⟩,⟨Z1856,Z5474,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6973,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3531,Z7789,(R u79 Z555 79)⟩,⟨Z1362,(R Z4744 u72 72),Z1362,Z1362⟩,⟨(R (R u103 Z2029 103) u111 111),Z5719,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2755 u62 62),Z7240,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2895 49),Z7510,(R u1 Z45 1)⟩,⟨(R u20 Z898 20),Z3765,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1532 93),Z4906,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2230,Z6755,Z2230,Z2230⟩⟩,⟨⟨Z263,(R u124 Z3093 124),Z7579,Z263⟩,⟨Z1131,(R Z4014 u72 72),Z1131,Z1131⟩,⟨Z1765,Z5106,Z1765,Z1765⟩,⟨(R u109 Z2357 109),Z6854,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z475,Z3323,Z7688,Z475⟩,⟨(R u20 Z1220 20),Z4471,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u45 Z1880 45),Z5544,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2553 113),Z7019,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3579,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1391,(R Z4767 u72 72),Z1391,Z1391⟩,⟨(R u103 Z2057 103),Z5774,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2780 126),Z7276,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z2975 124),Z7526,(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z3823,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1590 93),Z4962,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2255,Z6795,Z2255,Z2255⟩⟩,⟨⟨(R Z297 u72 72),(R u126 Z3201 126),Z7598,(R Z297 u72 72)⟩,⟨Z1154,Z4070,Z1154,Z1154⟩,⟨Z1820,Z5139,Z1820,Z1820⟩,⟨Z2452,Z6872,Z2452,Z2452⟩⟩,⟨⟨Z499,Z3372,Z7706,Z499⟩,⟨(R u93 Z1287 93),Z4550,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨(R u49 Z2590 49),Z7094,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z606,Z3635,Z606,Z606⟩,⟨Z1413,(R Z4819 u72 72),Z1413,Z1413⟩,⟨Z2133,Z6061,Z2133,Z2133⟩,⟨(R u103 Z2819 103),Z7321,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2852,Z7371,(R u1 Z12 1)⟩,⟨(R Z722 u77 77),Z3692,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u124 Z1455 124),(R Z4848 u72 72),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2177,Z6561,Z2177,Z2177⟩⟩,⟨⟨(R u20 Z153 20),(R u124 Z3026 124),Z7547,(R u20 Z153 20)⟩,⟨(R u20 Z1006 20),Z3861,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1658 u80 80),Z5003,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2283,Z6821,Z2283,Z2283⟩⟩,⟨⟨Z359,Z3264,Z7635,Z359⟩,⟨Z1190,Z4147,Z1190,Z1190⟩,⟨Z1840,Z5425,Z1840,Z1840⟩,⟨(R u49 Z2505 49),Z6951,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z538 u15 15),Z3455,Z7752,(R Z538 u15 15)⟩,⟨Z1347,Z4706,Z1347,Z1347⟩,⟨(R u103 Z2004 103),Z5667,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2677 u84 84),Z7216,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2878,Z7498,(R u65 Z30 65)⟩,⟨(R u16 Z797 16),Z3729,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z4871 u72 72),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2199,Z6724,Z2199,Z2199⟩⟩,⟨⟨(R u1 Z206 1),(R u124 Z3081 124),Z7567,(R u1 Z206 1)⟩,⟨Z1105,(R Z3979 u72 72),Z1105,Z1105⟩,⟨Z1749,Z5050,Z1749,Z1749⟩,⟨(R u109 Z2314 109),Z6838,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z408 1),(R u126 (R u124 Z3302 124) 126),Z7666,(R u1 Z408 1)⟩,⟨(R u20 Z1208 20),Z4378,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1860,Z5502,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6980,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z565,Z3538,Z7798,Z565⟩,⟨Z1374,(R Z4750 u72 72),Z1374,Z1374⟩,⟨Z2043,Z5732,Z2043,Z2043⟩,⟨Z2764,Z7244,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2928 113),Z7514,(R u65 Z65 65)⟩,⟨(R Z930 u84 84),Z3773,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4910,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2237 u111 111),Z6760,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z270,(R u124 Z3097 124),Z7583,Z270⟩,⟨Z1135,(R Z4027 u72 72),Z1135,Z1135⟩,⟨Z1789,Z5114,Z1789,Z1789⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6858,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z481,Z3327,Z7694,Z481⟩,⟨Z1236,Z4514,Z1236,Z1236⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5554,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z581,Z3593,Z581,Z581⟩,⟨Z1396,(R Z4802 u72 72),Z1396,Z1396⟩,⟨(R u103 Z2062 103),Z5802,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,Z7307,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u124 Z2983 124) 126),Z7531,(R u1 Z102 1)⟩,⟨(R u20 Z990 20),Z3827,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1594 93),Z4974,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2265 u60 60),Z6800,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z303,(R u126 (R Z3207 u125 125) 126),Z7606,Z303⟩,⟨Z1161,Z4083,Z1161,Z1161⟩,⟨Z1824,Z5144,Z1824,Z1824⟩,⟨Z2456,Z6877,Z2456,Z2456⟩⟩,⟨⟨Z503,Z3382,Z7715,Z503⟩,⟨Z1307,Z4595,Z1307,Z1307⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z7177,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3644,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u20 Z1418 20),(R Z4825 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2151,Z6097,Z2151,Z2151⟩,⟨(R u103 Z2823 103),Z7325,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2859,Z7386,(R u1 Z18 1)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z3710,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1470 29),(R Z4853 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2182,Z6577,Z2182,Z2182⟩⟩,⟨⟨(R u20 Z161 20),(R u124 Z3031 124),Z7551,(R u20 Z161 20)⟩,⟨(R u20 Z1010 20),Z3880,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2287 124),Z6826,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z363,Z3284,Z7639,Z363⟩,⟨Z1196,Z4155,Z1196,Z1196⟩,⟨Z1848,Z5433,Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z6958,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3472,Z7769,(R u79 Z543 79)⟩,⟨Z1353,(R Z4733 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2010 103),Z5692,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2713 113),Z7220,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨Z35,Z2884,Z7502,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z3735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z4885 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2212,Z6734,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3085 124),Z7571,(R u65 Z226 65)⟩,⟨Z1118,(R Z3998 u72 72),Z1118,Z1118⟩,⟨Z1754,Z5091,Z1754,Z1754⟩,⟨Z2329,Z6842,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z446 65),(R u126 Z3306 126),Z7672,(R u65 Z446 65)⟩,⟨(R u20 Z1212 20),Z4422,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1864,Z5516,Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z6984,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z569,Z3566,Z7821,Z569⟩,⟨Z1381,(R Z4756 u72 72),Z1381,Z1381⟩,⟨Z2047,Z5739,Z2047,Z2047⟩,⟨(R u126 Z2771 126),Z7249,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2942 u125 125),Z7518,(R u65 Z69 65)⟩,⟨Z934,Z3797,Z934,Z934⟩,⟨(R u29 Z1557 29),Z4915,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2242,Z6768,Z2242,Z2242⟩⟩,⟨⟨Z283,(R u124 Z3101 124),Z7587,Z283⟩,⟨Z1140,(R Z4034 u72 72),Z1140,Z1140⟩,⟨(R u103 Z1798 103),Z5123,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6862,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z486,Z3337,Z7698,Z486⟩,⟨(R (R Z1250 u72 72) u84 84),Z4526,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨(R u49 Z2576 49),Z7085,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z585,Z3613,Z585,Z585⟩,⟨Z1403,(R Z4807 u72 72),Z1403,Z1403⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨Z2809,Z7311,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z2987 124),Z7535,(R u65 Z116 65)⟩,⟨(R u20 Z994 20),Z3842,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1624,Z4981,Z1624,Z1624⟩,⟨Z2269,Z6808,Z2269,Z2269⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3216,Z7613,(R (R Z325 u15 15) u39 39)⟩,⟨Z1171,Z4099,Z1171,Z1171⟩,⟨Z1828,Z5158,Z1828,Z1828⟩,⟨(R (R Z2483 u80 80) u111 111),Z6887,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z508,Z3390,Z7727,Z508⟩,⟨Z1327,Z4604,Z1327,Z1327⟩,⟨Z1962,Z5633,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z7203,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3651,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1425,(R Z4831 u72 72),Z1425,Z1425⟩,⟨Z2158,Z6289,Z2158,Z2158⟩,⟨(R u103 Z2832 103),Z7336,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2865,Z7490,(R u65 Z22 65)⟩,⟨(R u16 Z789 16),Z3718,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1477 29),(R Z4859 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2186,Z6629,Z2186,Z2186⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u124 Z3035 124),Z7555,(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1070 93),Z3884,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2298 45),Z6830,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u16 Z367 16),(R u126 Z3293 126),Z7644,(R u16 Z367 16)⟩,⟨Z1200,Z4170,Z1200,Z1200⟩,⟨Z1852,Z5459,Z1852,Z1852⟩,⟨(R u113 Z2513 113),Z6969,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z547,Z3510,Z7775,Z547⟩,⟨Z1357,(R Z4739 u72 72),Z1357,Z1357⟩,⟨(R (R u103 Z2024 103) u111 111),Z5710,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2731 u125 125),Z7227,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2889,Z7506,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3758,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z4893 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2219,Z6751,Z2219,Z2219⟩⟩,⟨⟨Z247,(R u124 Z3089 124),Z7575,Z247⟩,⟨Z1122,(R Z4008 u72 72),Z1122,Z1122⟩,⟨Z1760,Z5098,Z1760,Z1760⟩,⟨(R u45 Z2334 45),Z6849,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z459,Z3317,Z7683,Z459⟩,⟨Z1216,Z4451,Z1216,Z1216⟩,⟨Z1868,Z5532,Z1868,Z1868⟩,⟨(R u113 Z2549 113),Z6994,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z573,Z3574,Z7844,Z573⟩,⟨Z1385,(R Z4761 u72 72),Z1385,Z1385⟩,⟨(R Z2051 u39 39),Z5749,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u126 Z2775 126),Z7257,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2967 u60 60) u62 62),Z7522,Z88⟩,⟨Z979,Z3813,Z979,Z979⟩,⟨(R u93 Z1580 93),Z4955,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2247,Z6773,Z2247,Z2247⟩⟩,⟨⟨Z293,(R u45 (R u29 Z3121 29) 45),Z7591,Z293⟩,⟨Z1145,Z4051,Z1145,Z1145⟩,⟨Z1811,Z5131,Z1811,Z1811⟩,⟨Z2435,Z6867,Z2435,Z2435⟩⟩,⟨⟨Z492,Z3353,Z7702,Z492⟩,⟨Z1254,Z4535,Z1254,Z1254⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u49 Z2586 49),Z7089,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,⟨Z1408,(R Z4813 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2115 109),Z5993,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z7315,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z2991 126),Z7539,(R u65 Z126 65)⟩,⟨(R u20 Z998 20),Z3849,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1643,Z4987,Z1643,Z1643⟩,⟨(R u124 Z2274 124),Z6812,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3235,Z7625,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1177,Z4104,Z1177,Z1177⟩,⟨Z1832,Z5173,Z1832,Z1832⟩,⟨(R u49 Z2490 49),Z6911,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z512,Z3420,Z7734,Z512⟩,⟨Z1332,Z4656,Z1332,Z1332⟩,⟨Z1968,Z5653,Z1968,Z1968⟩,⟨Z2628,Z7207,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z684 16),Z3672,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1440,(R Z4837 u72 72),Z1440,Z1440⟩,⟨Z2162,Z6369,Z2162,Z2162⟩,⟨Z2841,Z7345,Z2841,Z2841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2847,Z7354,(R u1 Z7 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z3689,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u124 Z1449 124),(R Z4843 u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2172,Z6533,Z2172,Z2172⟩⟩,⟨⟨Z141,(R Z3022 u60 60),Z7544,Z141⟩,⟨(R u20 Z1003 20),Z3855,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1655 u80 80),Z4998,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u124 Z2280 124),Z6818,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z356,(R (R Z3260 u111 111) u125 125),Z7630,Z356⟩,⟨Z1184,Z4138,Z1184,Z1184⟩,⟨Z1837,Z5186,Z1837,Z1837⟩,⟨(R u49 Z2497 49),Z6948,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3451,Z7744,(R Z534 u15 15)⟩,⟨Z1343,Z4694,Z1343,Z1343⟩,⟨Z1974,Z5662,Z1974,Z1974⟩,⟨(R u124 Z2665 124),Z7213,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2871,Z7495,(R u65 Z27 65)⟩,⟨(R u16 Z794 16),Z3725,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1489 93),(R Z4867 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2196,Z6719,Z2196,Z2196⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3051,Z7561,(R (R Z193 u72 72) u84 84)⟩,⟨Z1091,(R Z3975 u72 72),Z1091,Z1091⟩,⟨Z1734,Z5042,Z1734,Z1734⟩,⟨(R u45 Z2306 45),Z6835,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3299,Z7656,(R u16 Z373 16)⟩,⟨Z1205,Z4350,Z1205,Z1205⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3533,Z7793,(R u79 Z556 79)⟩,⟨Z1368,(R Z4745 u72 72),Z1368,Z1368⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨(R Z2756 u62 62),Z7241,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2916,Z7511,(R u65 Z62 65)⟩,⟨Z926,Z3767,Z926,Z926⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4907,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2231,Z6756,Z2231,Z2231⟩⟩,⟨⟨Z267,(R u124 Z3094 124),Z7580,Z267⟩,⟨Z1132,(R Z4015 u72 72),Z1132,Z1132⟩,⟨(R Z1786 u39 39),Z5108,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6855,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z478,Z3324,Z7689,Z478⟩,⟨Z1221,Z4475,Z1221,Z1221⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5545,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2554 113),Z7021,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3582,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1392,(R Z4799 u72 72),Z1392,Z1392⟩,⟨(R u103 Z2058 103),Z5775,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2783,Z7281,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z2976 124),Z7528,(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z3824,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z4965,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2257,Z6797,Z2257,Z2257⟩⟩,⟨⟨Z298,(R u126 Z3202 126),Z7602,Z298⟩,⟨Z1155,Z4075,Z1155,Z1155⟩,⟨Z1821,Z5141,Z1821,Z1821⟩,⟨(R u16 Z2453 16),Z6873,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z500,Z3373,Z7710,Z500⟩,⟨(R u93 Z1292 93),Z4551,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1949,Z5604,Z1949,Z1949⟩,⟨(R u49 Z2591 49),Z7096,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z607,Z3637,Z607,Z607⟩,⟨Z1414,(R Z4820 u72 72),Z1414,Z1414⟩,⟨Z2136,Z6065,Z2136,Z2136⟩,⟨Z2820,Z7322,Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2856,Z7372,(R u1 Z14 1)⟩,⟨(R u79 Z767 79),Z3696,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u124 Z1458 124),(R Z4849 u72 72),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2178,Z6565,Z2178,Z2178⟩⟩,⟨⟨(R u20 Z158 20),(R u124 Z3028 124),Z7548,(R u20 Z158 20)⟩,⟨(R u20 Z1007 20),Z3866,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5005,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2284 124),Z6822,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z360,Z3272,Z7636,Z360⟩,⟨Z1191,Z4148,Z1191,Z1191⟩,⟨Z1845,Z5426,Z1845,Z1845⟩,⟨(R u113 Z2506 113),Z6952,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3456,Z7757,(R u79 Z539 79)⟩,⟨Z1348,Z4707,Z1348,Z1348⟩,⟨(R u103 Z2006 103),Z5668,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2681,Z7217,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2879,Z7499,(R u65 Z31 65)⟩,⟨(R u16 (R Z799 u15 15) 16),Z3730,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1501 29),(R Z4872 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2209,Z6725,Z2209,Z2209⟩⟩,⟨⟨(R u1 Z207 1),(R u124 Z3082 124),Z7568,(R u1 Z207 1)⟩,⟨Z1107,(R Z3980 u72 72),Z1107,Z1107⟩,⟨Z1750,Z5053,Z1750,Z1750⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z434 65),(R u126 (R u124 Z3303 124) 126),Z7667,(R u65 Z434 65)⟩,⟨Z1209,Z4383,Z1209,Z1209⟩,⟨Z1861,Z5505,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z6981,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3540,Z7802,(R u16 Z566 16)⟩,⟨Z1375,(R Z4753 u72 72),Z1375,Z1375⟩,⟨Z2044,Z5733,Z2044,Z2044⟩,⟨(R u126 Z2768 126),Z7245,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2933 113),Z7515,(R u65 Z66 65)⟩,⟨(R Z931 u84 84),Z3793,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1553,Z4911,Z1553,Z1553⟩,⟨(R Z2238 u111 111),Z6761,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z273,(R u124 Z3098 124),Z7584,Z273⟩,⟨Z1136,(R Z4030 u72 72),Z1136,Z1136⟩,⟨(R Z1791 u39 39),Z5116,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2362 109),Z6859,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z482,Z3328,Z7695,Z482⟩,⟨Z1242,Z4515,Z1242,Z1242⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5567,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2558 113),Z7082,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3594,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1400,(R Z4803 u72 72),Z1400,Z1400⟩,⟨(R u103 Z2064 103),Z5807,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2802,Z7308,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 (R u124 Z2984 124) 126),Z7532,(R u1 Z103 1)⟩,⟨(R u20 Z991 20),Z3829,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z4975,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2266 u60 60),Z6804,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z321 u15 15),(R u126 (R Z3208 u125 125) 126),Z7610,(R Z321 u15 15)⟩,⟨Z1167,Z4087,Z1167,Z1167⟩,⟨Z1825,Z5147,Z1825,Z1825⟩,⟨Z2472,Z6880,Z2472,Z2472⟩⟩,⟨⟨Z504,Z3384,Z7716,Z504⟩,⟨Z1309,Z4599,Z1309,Z1309⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨(R u113 Z2605 113),Z7180,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3645,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1419,(R Z4826 u72 72),Z1419,Z1419⟩,⟨Z2152,Z6177,Z2152,Z2152⟩,⟨(R u103 Z2827 103),Z7326,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2860,Z7387,(R u65 Z19 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z3712,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1473 29),(R Z4854 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2183,Z6581,Z2183,Z2183⟩⟩,⟨⟨Z163,(R u124 Z3032 124),Z7552,Z163⟩,⟨Z1042,Z3881,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5011,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2288 124),Z6827,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u16 Z364 16),(R Z3289 u60 60),Z7640,(R u16 Z364 16)⟩,⟨Z1197,Z4163,Z1197,Z1197⟩,⟨Z1849,Z5438,Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z6959,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3503,Z7770,(R u79 Z544 79)⟩,⟨Z1354,(R Z4736 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2013 103),Z5693,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2714 113),Z7224,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2885,Z7503,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3738,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R Z4888 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2213,Z6743,Z2213,Z2213⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3086 124),Z7572,(R u65 Z227 65)⟩,⟨Z1119,(R Z4002 u72 72),Z1119,Z1119⟩,⟨Z1755,Z5093,Z1755,Z1755⟩,⟨(R u45 Z2330 45),Z6845,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z447 65),(R u124 Z3307 124),Z7674,(R u65 Z447 65)⟩,⟨(R u20 Z1213 20),Z4426,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1865,Z5521,Z1865,Z1865⟩,⟨(R u49 Z2530 49),Z6989,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3568,Z7825,(R u16 Z570 16)⟩,⟨Z1382,(R Z4757 u72 72),Z1382,Z1382⟩,⟨Z2048,Z5742,Z2048,Z2048⟩,⟨Z2772,Z7251,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2946,Z7519,(R u65 Z70 65)⟩,⟨Z936,Z3799,Z936,Z936⟩,⟨(R u29 Z1564 29),Z4916,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2243,Z6769,Z2243,Z2243⟩⟩,⟨⟨Z290,(R u124 Z3102 124),Z7588,Z290⟩,⟨Z1141,(R Z4046 u72 72),Z1141,Z1141⟩,⟨(R u103 Z1808 103),Z5127,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u45 Z2383 45),Z6863,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z488,Z3339,Z7699,Z488⟩,⟨(R Z1251 u72 72),Z4527,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨(R u49 Z2577 49),Z7086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z593,Z3614,Z593,Z593⟩,⟨Z1404,(R Z4808 u72 72),Z1404,Z1404⟩,⟨(R Z2082 u72 72),Z5859,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2810 u39 39),Z7312,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z2988 124),Z7536,(R u65 Z117 65)⟩,⟨(R u20 Z995 20),Z3843,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1625 16),Z4984,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u124 Z2271 124),Z6809,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3232,Z7614,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1172,Z4100,Z1172,Z1172⟩,⟨Z1829,Z5160,Z1829,Z1829⟩,⟨(R (R Z2484 u80 80) u111 111),Z6896,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z509,Z3397,Z7728,Z509⟩,⟨Z1328,Z4619,Z1328,Z1328⟩,⟨Z1963,Z5638,Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z7204,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z671,Z3654,Z671,Z671⟩,⟨(R u20 Z1427 20),(R Z4832 u72 72),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2159,Z6353,Z2159,Z2159⟩,⟨(R u103 Z2833 103),Z7341,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2867,Z7491,(R u65 Z23 65)⟩,⟨(R u16 Z790 16),Z3719,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1483 29),(R Z4861 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2187,Z6633,Z2187,Z2187⟩⟩,⟨⟨(R Z189 u72 72),Z3037,Z7556,(R Z189 u72 72)⟩,⟨(R u93 Z1076 93),Z3885,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5020,Z1712,Z1712⟩,⟨(R u45 Z2299 45),Z6831,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u16 Z368 16),(R u126 Z3294 126),Z7645,(R u16 Z368 16)⟩,⟨Z1201,Z4171,Z1201,Z1201⟩,⟨Z1853,Z5460,Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z6970,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z548,Z3527,Z7776,Z548⟩,⟨Z1358,(R Z4740 u72 72),Z1358,Z1358⟩,⟨(R (R u103 Z2025 103) u111 111),Z5712,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2734,Z7236,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2891,Z7507,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3760,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),(R Z4894 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2223,Z6752,Z2223,Z2223⟩⟩,⟨⟨Z251,(R u124 Z3090 124),Z7576,Z251⟩,⟨Z1124,(R Z4009 u72 72),Z1124,Z1124⟩,⟨Z1761,Z5102,Z1761,Z1761⟩,⟨(R u45 Z2336 45),Z6850,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z469,Z3318,Z7684,Z469⟩,⟨Z1217,Z4452,Z1217,Z1217⟩,⟨Z1869,Z5536,Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z7000,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z574,Z3575,Z7846,Z574⟩,⟨Z1386,(R Z4762 u72 72),Z1386,Z1386⟩,⟨(R Z2052 u39 39),Z5757,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 Z2777 126),Z7259,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2968 u60 60) u62 62),Z7523,(R u1 Z89 1)⟩,⟨Z980,Z3818,Z980,Z980⟩,⟨(R u93 Z1581 93),Z4957,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2249,Z6777,Z2249,Z2249⟩⟩,⟨⟨(R Z294 u72 72),(R u45 (R u29 Z3124 29) 45),Z7593,(R Z294 u72 72)⟩,⟨Z1146,Z4052,Z1146,Z1146⟩,⟨Z1815,Z5133,Z1815,Z1815⟩,⟨(R u16 Z2442 16),Z6868,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z496,Z3355,Z7703,Z496⟩,⟨(R u29 Z1255 29),Z4536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5599,Z1945,Z1945⟩,⟨(R u49 Z2587 49),Z7090,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z600,Z3620,Z600,Z600⟩,⟨Z1409,(R Z4814 u72 72),Z1409,Z1409⟩,⟨(R u109 Z2116 109),Z6001,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),Z7317,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2999,Z7540,(R u65 Z127 65)⟩,⟨(R u20 Z999 20),Z3850,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1647,Z4990,Z1647,Z1647⟩,⟨Z2275,Z6813,Z2275,Z2275⟩⟩,⟨⟨(R u103 Z345 103),Z3237,Z7626,(R u103 Z345 103)⟩,⟨Z1179,Z4107,Z1179,Z1179⟩,⟨Z1833,Z5174,Z1833,Z1833⟩,⟨(R u49 Z2491 49),Z6918,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z522,Z3422,Z7735,Z522⟩,⟨Z1333,Z4671,Z1333,Z1333⟩,⟨Z1969,Z5654,Z1969,Z1969⟩,⟨(R u20 Z2647 20),Z7208,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z696,Z3674,Z696,Z696⟩,⟨Z1442,(R Z4838 u72 72),Z1442,Z1442⟩,⟨Z2164,Z6371,Z2164,Z2164⟩,⟨Z2842,Z7346,Z2842,Z2842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35913 ok35913)
