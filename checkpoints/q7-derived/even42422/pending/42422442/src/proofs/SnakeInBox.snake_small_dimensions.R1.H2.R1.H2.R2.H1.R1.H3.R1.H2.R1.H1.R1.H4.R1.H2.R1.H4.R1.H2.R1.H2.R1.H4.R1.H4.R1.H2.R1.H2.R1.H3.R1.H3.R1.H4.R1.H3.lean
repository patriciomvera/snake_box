import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 1044949473161969744) (lf 57349)) (node (lf 1071961176664227982) (lf 1008901980485435427) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 139650862661696) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 8265042170506912530496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957888523) (lf 3162467) (lf 1107994367903711240) (lf 24740957888523)) (node (lf 135252682399910) (lf 1144019869408149568) (lf 135252682399910) (lf 135252682399910)) (node (lf 2040033) (lf 7822338307344378200092) (lf 2040033) (lf 2040033)) (node (lf 132507124957392) (lf 137998104625160) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 1062940778772758566) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 1144037461594194016) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 8855256902879259574312) (lf 942181) (lf 942181)) (node (lf 140204310192311) (lf 891797947900542990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7046766631) (lf 1144001175226966046) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 123156577386536) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 9298077842039919706156) (lf 16040911015) (lf 16040911015)) (node (lf 8389599297) (lf 882796796832153638) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1108013062084804712) (lf 1597579)) (node (lf 1466419) (lf 864790088998453300) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 139651667968076) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438324303) (lf 9150666030031676768320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 25840603750411) (lf 3244399) (lf 8707754992490189996044) (lf 25840603750411)) (node (lf 1007679) (lf 954875282128011340) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 7084333437505344225310) (lf 2056403) (lf 2056403)) (node (lf 68727329169461) (lf 114359611817992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 15033983072) (lf 1107999865461932088) (lf 352291)) (node (lf 614467) (lf 1144050653250650179) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9150485872852442087464) (lf 1990887) (lf 1990887)) (node (lf 66528306077753) (lf 138001863180308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127554691580068) (lf 1135014319756378152) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388921925) (lf 136350985551916) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 9150449847353957941294) (lf 136905372803303) (lf 136905372803303)) (node (lf 3449251) (lf 1130538757541249062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 114354578161672) (lf 13221798021)) (node (lf 64325255864341) (lf 878307492667850806) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832804037) (lf 136353804124246) (lf 14832804037) (lf 14832804037)) (node (lf 1080995317913796782) (lf 9372062992111659581512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190509587) (lf 3391869) (lf 1107976775717404694) (lf 46731190509587)) (node (lf 2056363) (lf 136347495546947) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 9298077834343338311710) (lf 15101305037) (lf 15101305037)) (node (lf 139104664461493) (lf 137998104690700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 819744752848519196) (lf 9076734941847163109446) (lf 99517413499013)) (node (lf 125908377247941) (lf 117658213859356) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9371900844932887904296) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 137999849668630) (lf 2072701) (lf 2072701))) (node (node (lf 4094009381) (lf 918841537910636588) (lf 4094009381) (lf 4094009381)) (node (lf 121510062301381) (lf 100067638165556) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 9298276001523035996206) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195157) (lf 135250333057080) (lf 3195157) (lf 3195157)))) (node (node (node (lf 108862792384647) (lf 3539285) (lf 1062940778772611080) (lf 108862792384647)) (node (lf 34638441930775) (lf 1144021519950659638) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951430) (lf 7379454319987958022172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7584194665) (lf 9372026976508780085344) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286299) (lf 11275624488) (lf 1098968476816965668) (lf 1286299)) (node (lf 12685058205) (lf 1144030866671910996) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 7379481348182792060968) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519593046) (lf 1062934733606715404) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 127005338443943) (lf 819744752982736926) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 117658348077086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 7527082324569524437036) (lf 7986815079) (lf 7986815079)) (node (lf 1148555360443678910) (lf 90170355810340) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3154468903) (lf 1144021519279570988) (lf 3154468903) (lf 3154468903)) (node (lf 44535523106831) (lf 116560447045686) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930637) (lf 9298167918430513791028) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522847) (lf 1107993268728021060) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 1071971070926241872) (lf 77978150488493595035746308)) (node (lf 7583686701) (lf 1080959579020197934) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395977) (lf 123158724870216) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 9150503900445091135552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 3539303) (lf 1107999865461932040) (lf 9887797121270128132100)) (node (lf 66524279136309) (lf 918844288233209928) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 9298113862040845713436) (lf 680011) (lf 680011)) (node (lf 16577896691) (lf 16844488712) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953313437) (lf 13691805772) (lf 8560181054193896308774) (lf 12953313437)) (node (lf 17114341567) (lf 1117024657037197379) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 7379562412976084877352) (lf 942183) (lf 942183)) (node (lf 9150697582724241866934) (lf 1130531059349127182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825541157) (lf 819747494782369827) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 139649252048936) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 9298239971626505338924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8121098337) (lf 1130512369261789222) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1099008061853302892) (lf 872488965)) (node (lf 12148170899) (lf 954862087988478004) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 16107044942) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 9372062987713613070400) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105863866925062) (lf 3178869) (lf 891790796243009550) (lf 9961593105863866925062)) (node (lf 1548467) (lf 1080976068271767619) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 9150368773764572102686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028083) (lf 129752774836232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400995) (lf 16644333688) (lf 8560181070686570725444) (lf 1400995)) (node (lf 1663171) (lf 1144052856904466556) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 7896125290236420390952) (lf 1925315) (lf 1925315)) (node (lf 16712130793) (lf 127553751547924) (lf 16712130793) (lf 16712130793))) (node (node (lf 15570641060) (lf 783720896249823267) (lf 15570641060) (lf 15570641060)) (node (lf 59928820162573) (lf 100067235512366) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 8855337970971087274030) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178761) (lf 108859906113592) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3440973) (lf 108856348950536) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 954863187500105782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 136354475212896) (lf 65426781003847) (lf 65426781003847)) (node (lf 1974385) (lf 8855401037858544992332) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 3359103) (lf 1044942872669356054) (lf 30238650327059)) (node (lf 4362575917) (lf 139646433083459) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 9150666011339979096094) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618382004) (lf 1130494775330652172) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8412490009117514285188) (lf 1116982328255512604) (lf 9003056057440805912656) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 138548935098396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 9150593959243499175976) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054703836) (lf 108862053597206) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7315234829) (lf 963864884029186092) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 12080234548) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 9150404814656219037748) (lf 7449976939) (lf 7449976939)) (node (lf 3326231) (lf 1130512371275055172) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152082650513412) (lf 3539287) (lf 127550328602632) (lf 9740205152082650513412)) (node (lf 65424767508503) (lf 954868679756505152) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843415) (lf 6715398554930970476572) (lf 1843415) (lf 1843415)) (node (lf 7584161873) (lf 9298276037806919712880) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286173) (lf 13087637548) (lf 8707755005684329529380) (lf 1286173)) (node (lf 16980091037) (lf 1117010363385823299) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 8855220874082240544808) (lf 17114603743) (lf 17114603743)) (node (lf 136905775538391) (lf 1098963530625744908) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005875364007) (lf 86866653634590) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 138549069316126) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 7527091331768779194412) (lf 7449927751) (lf 7449927751)) (node (lf 8523849849) (lf 1130512369127571492) (lf 8523849849) (lf 8523849849))) (node (node (lf 7449468943) (lf 819750794189783086) (lf 7449468943) (lf 7449468943)) (node (lf 43435743043599) (lf 136351656640566) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630988) (lf 8265006136212335362102) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260709) (lf 1044943975603830854) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1107999867945271376) (lf 1335429)) (node (lf 4362444841) (lf 1135002774548742190) (lf 4362444841) (lf 4362444841)) (node (lf 101553901350691461298487368) (lf 139651399532616) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368015970476) (lf 8855401031261475225664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552966797) (lf 3260777) (lf 738667307118788620) (lf 112711552966797)) (node (lf 35737953542185) (lf 1080973874818842696) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 6346436652957855711262) (lf 1810635) (lf 1810635)) (node (lf 16577880243) (lf 91269867290632) (lf 16577880243) (lf 16577880243))) (node (node (lf 15101075615) (lf 14227767331) (lf 936856480001851448) (lf 15101075615)) (node (lf 12819226783) (lf 1135039060579942512) (lf 12819226783) (lf 12819226783)) (node (lf 942115) (lf 9298023796645367906344) (lf 942115) (lf 942115)) (node (lf 8121147509) (lf 1130534357884059662) (lf 8121147509) (lf 8121147509))) (node (node (lf 57728185999397) (lf 918841537642201128) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638077641) (lf 105564659515436) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 819750794927980590) (lf 57731139051561) (lf 57731139051561)) (node (lf 14167666970339759226944) (lf 1130531060959739942) (lf 14167666970339759226944) (lf 14167666970339759226944)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1108015258960576620) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 1080962874132160564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 9371864833728054919240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86871016292486) (lf 3252619) (lf 936838887815544852) (lf 86871016292486)) (node (lf 1564851) (lf 1135019269370642508) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 8855247890182446678046) (lf 8389402717) (lf 8389402717)) (node (lf 139104664576181) (lf 134150821412872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 16912449603) (lf 8707800059272789360708) (lf 88253503491431971867082756)) (node (lf 46734412128261) (lf 95667980976156) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 9371864816135868874792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 130852286480404) (lf 1024123) (lf 1024123))) (node (node (lf 11611234443) (lf 810742501865848876) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 11677581358) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 9150503890549486485550) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293449) (lf 127553751547960) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 90163711868936) (lf 2617368583)) (node (lf 1098981675319574692) (lf 1080963973643788342) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104422856248672326) (lf 138554572243056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7584211053) (lf 1144046255204073550) (lf 7584211053) (lf 7584211053))) (node (node (lf 10256632915856606773254) (lf 3244417) (lf 1108015258624950294) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 1008922871206674499) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 7084324435803647606824) (lf 16980353181) (lf 16980353181)) (node (lf 2023543) (lf 882790748511567884) (lf 2023543) (lf 2023543))) (node (node (lf 30239724216359) (lf 1144021518205829148) (lf 9076870070726705397868) (lf 30239724216359)) (node (lf 47834058006599) (lf 95668115193886) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 9298239969427482083368) (lf 16443613413) (lf 16443613413)) (node (lf 9335178535360133824700) (lf 138004279394326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130303739076749) (lf 1080958476085649452) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 9371810779537410097204) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 1130531062973005892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006739467) (lf 3473755) (lf 891820483057057800) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 1080969474624847936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101239497) (lf 9297942725255005323292) (lf 15101239497) (lf 15101239497)) (node (lf 132507192107241) (lf 10402881544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164998020038606860) (lf 13087653934) (lf 8781587017975575740452) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1080987066810892384) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621446814) (lf 7527082322370501181480) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140204444672183) (lf 85221680775182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8486322024707295297670) (lf 963857187447791646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 98967321215016) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 7896107278036934131756) (lf 6912794663) (lf 6912794663)) (node (lf 8523817073) (lf 1130517866685792292) (lf 8523817073) (lf 8523817073))) (node (node (lf 131403384971431) (lf 900815593925050414) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 112163071557696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 9150539923744552026166) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211559) (lf 1130533262130511942) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1071984265065775208) (lf 1335431)) (node (lf 1369155862459154472) (lf 1144009973803499566) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 132506252353741) (lf 123158993305676) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 8855446067257749012544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453707914) (lf 3195245) (lf 882782497342423052) (lf 918828892453707914)) (node (lf 94300641436780481776877608) (lf 1144024264971190339) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827019) (lf 6420241643651337650206) (lf 1827019) (lf 1827019)) (node (lf 68727597867093) (lf 107762541953032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843393) (lf 14362001475) (lf 1044943972181000248) (lf 1843393)) (node (lf 532537) (lf 1135043456478969976) (lf 532537) (lf 532537)) (node (lf 1990885) (lf 7822320299542938452008) (lf 1990885) (lf 1990885)) (node (lf 8121147449) (lf 91269867290644) (lf 8121147449) (lf 8121147449))) (node (node (lf 7046766601) (lf 1080956277062172707) (lf 7046766601) (lf 7046766601)) (node (lf 99740291179273090748661770) (lf 116559775957036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 9371765740242601426990) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 1130534359494672422) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 1108016360619688046) (lf 4630683653)) (node (lf 64324987412517) (lf 1144013272338382900) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 138552693194836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773485231) (lf 1144024264971239496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 3449251) (lf 1044949469739221012) (lf 783713206178758790)) (node (lf 1466539) (lf 116553870327875) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 9298023791147809767454) (lf 6241820701) (lf 6241820701)) (node (lf 136905641205973) (lf 698136016963354636) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95119098552453) (lf 17047249022) (lf 9076861041537218084932) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 109961632350236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1134999473396236328) (lf 7047258181) (lf 7047258181)) (node (lf 2072827) (lf 135250333057044) (lf 2072827) (lf 2072827))) (node (node (lf 8633859947400709554314) (lf 900814494413422636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 131953073193006) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 1144009971320078382) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244301) (lf 130852286480440) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 91263223513096) (lf 4765048839)) (node (lf 134153036538020) (lf 1116999922186387510) (lf 134153036538020) (lf 134153036538020)) (node (lf 14430134471) (lf 139654889193596) (lf 14430134471) (lf 14430134471)) (node (lf 925807) (lf 9298239994716249522262) (lf 925807) (lf 925807))) (node (node (lf 237595) (lf 10940039198) (lf 8707610890496253411364) (lf 237595)) (node (lf 12953559213) (lf 1135023665269669972) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 8855211866882985787432) (lf 6510338127) (lf 6510338127)) (node (lf 66528440148023) (lf 936825696562053132) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88859811120682653817520134) (lf 783715955963707422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 109961766567966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 9372080988917983051816) (lf 16443547813) (lf 16443547813)) (node (lf 140204310388959) (lf 138004682096662) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1062952877763674252) (lf 1135001675037114412) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 105565330604086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 9150485879449511854132) (lf 1941613) (lf 1941613)) (node (lf 3408159) (lf 1130534361507938372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476770955) (lf 3375457) (lf 1107993268392067080) (lf 11476770955)) (node (lf 104465887019174) (lf 1116999922857476160) (lf 104465887019174) (lf 104465887019174)) (node (lf 1745097) (lf 9371765730346996776988) (lf 1745097) (lf 1745097)) (node (lf 1085498367919587536) (lf 130852286586990) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696838159) (lf 12215148598) (lf 9076897052742051069988) (lf 34636696838159)) (node (lf 4228309023) (lf 1117015860944044099) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 7379517376979811090472) (lf 1843421) (lf 1843421)) (node (lf 140204310421719) (lf 85221681070094) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 22542605918217) (lf 1116979577060089886) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 112161460944936) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 918828887218683948) (lf 15638257863) (lf 15638257863)) (node (lf 8523751489) (lf 1098968479434702884) (lf 8523751489) (lf 8523751489))) (node (node (lf 855780147877691534) (lf 918829986596020270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 123158187999296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 9150666024534118629430) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326247) (lf 1130537660177088582) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 1130531063778312272) (lf 90117)) (node (lf 8781505959233624260750) (lf 1008901984982138926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 112163608428616) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 9371846814931498893376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217805837) (lf 3195235) (lf 1044949469739221000) (lf 42334217805837)) (node (lf 1107989974220161190) (lf 1144019866924638272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040009) (lf 9298077833243826683932) (lf 2040009) (lf 2040009)) (node (lf 132506990739664) (lf 85221680726024) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 7305793449980110340134) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1144037459110920259) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 9150404808059149271080) (lf 827459) (lf 827459)) (node (lf 9372063017957968363734) (lf 936833944174329870) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 31338833174537) (lf 774711505823563816) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 131952670539816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 9371864818334892130348) (lf 16577781959) (lf 16577781959)) (node (lf 8389533793) (lf 1130511269750145062) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1130538761970434152) (lf 1597587)) (node (lf 3691421747) (lf 918833285130903604) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 14227767374) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826438291503) (lf 9298239982621621616704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 43432789794827) (lf 3285391) (lf 9076861010750892507148) (lf 43432789794827)) (node (lf 417835) (lf 954875276826345539) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 7379481342685233922078) (lf 1728667) (lf 1728667)) (node (lf 112434676557187077582389332) (lf 138002668584968) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 417827) (lf 16107462768) (lf 1099005860212703288) (lf 417827)) (node (lf 680003) (lf 1144050657881211000) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9298059825442386935848) (lf 1892547) (lf 1892547)) (node (lf 8121032761) (lf 108862053597204) (lf 8121032761) (lf 8121032761))) (node (node (lf 127554691580068) (lf 1144006672784883747) (lf 127554691580068) (lf 127554691580068)) (node (lf 51132727140421) (lf 138550008840236) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 9298023799943902789678) (lf 132506789404873) (lf 132506789404873)) (node (lf 3482023) (lf 107762541953080) (lf 3482023) (lf 3482023)))) (node (node (node (lf 107763146522757) (lf 3162443) (lf 127550328307720) (lf 107763146522757)) (node (lf 64324987297813) (lf 900827140072210486) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416773) (lf 138552827412566) (lf 16443416773) (lf 16443416773)) (node (lf 1144046262788374702) (lf 1080976068271784012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801187861) (lf 3416479) (lf 134148203675670) (lf 46732801187861)) (node (lf 2056347) (lf 136352529055822) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 963857187447881758) (lf 16980386013) (lf 16980386013)) (node (lf 139104664330421) (lf 85221546573836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 918841536836894748) (lf 9003056051943247773766) (lf 125906229502117)) (node (lf 117111747289221) (lf 123155772080156) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 8265105207707556298792) (lf 7852564549) (lf 7852564549)) (node (lf 8389566573) (lf 16844783638) (lf 8389566573) (lf 8389566573))) (node (node (lf 3020201997) (lf 94568939372588) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 105565196386356) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 9372062977818008420398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277077) (lf 138005219033144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972292462395396) (lf 3359063) (lf 107756703383560) (lf 1188972292462395396)) (node (lf 65425170178103) (lf 900827140743299136) (lf 65425170178103) (lf 65425170178103)) (node (lf 15101255893) (lf 7527028272577902870556) (lf 15101255893) (lf 15101255893)) (node (lf 7584194641) (lf 9298276029010826690656) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302683) (lf 13087604776) (lf 7674728330355460833316) (lf 1302683)) (node (lf 16980091061) (lf 1008923970718318659) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 7527055300772736909352) (lf 6376054815) (lf 6376054815)) (node (lf 113038991888536552793096246) (lf 1130533258238197772) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100616656707719) (lf 864777994370547742) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 123155906297886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 8855247897879028072492) (lf 7047274567) (lf 7047274567)) (node (lf 1148555360443547838) (lf 882795697320525860) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3154436111) (lf 810743601377476654) (lf 3154436111) (lf 3154436111)) (node (lf 61029271347279) (lf 117659958689846) (lf 61029271347279) (lf 61029271347279)) (node (lf 68727060930605) (lf 9298276004821570879540) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 1130538759554515012) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1130534362313244752) (lf 1106053)) (node (lf 4362461225) (lf 1080959575597277230) (lf 4362461225) (lf 4362461225)) (node (lf 62127843418185) (lf 131954818023496) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 963875879145553984) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797121271134789636) (lf 3178857) (lf 1099005860212703240) (lf 9887797121271134789636)) (node (lf 35737953558569) (lf 109962102161480) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 9150548916650155622428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662547) (lf 10402054152) (lf 16443662547) (lf 16443662547))) (node (node (lf 15100797085) (lf 639011) (lf 9076861025044543668262) (lf 15100797085)) (node (lf 12819292335) (lf 1117024662070427760) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 8265006128515753967656) (lf 843843) (lf 843843)) (node (lf 9372063017957162926262) (lf 1062934733740933134) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2751766537) (lf 819747502097350696) (lf 2751766537) (lf 2751766537)) (node (lf 14027399365) (lf 95669054717996) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 7527082325669036064814) (lf 1908841) (lf 1908841)) (node (lf 8121098305) (lf 936839992360697894) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1130537662727225452) (lf 1409359877)) (node (lf 16308936883) (lf 954862082686738484) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 16643981390) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332567638062) (lf 9372081002112122585152) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 96217938911371) (lf 3195253) (lf 7674737325460087685134) (lf 96217938911371)) (node (lf 1548459) (lf 1080976073842098252) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 9297942726354516951070) (lf 1810525) (lf 1810525)) (node (lf 136905641320661) (lf 138004547862536) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1466531) (lf 16643981379) (lf 9002902928456405270596) (lf 1466531)) (node (lf 1728707) (lf 86871887822876) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 8855355982071061905448) (lf 1925283) (lf 1925283)) (node (lf 16712114409) (lf 138004279394324) (lf 16712114409) (lf 16712114409))) (node (node (lf 3154485291) (lf 783720904101576748) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 105564793733166) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 9298059828740921819182) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 138001997414456) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 114354578178056) (lf 2617319431)) (node (lf 93091568025196665124454420) (lf 954863182198366262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 138553498501216) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856946281) (lf 9298239989218691383372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371475) (lf 3383707) (lf 936857579513495574) (lf 47830836371475)) (node (lf 4362575901) (lf 139651063988302) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 9298239963929923944478) (lf 14832803997) (lf 14832803997)) (node (lf 9150688575524852891828) (lf 85221546852364) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8412526037914533249156) (lf 1116999920441557020) (lf 9076843033735778336848) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 139648446742556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 9298167911833444024360) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054703804) (lf 138001997414422) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 59926403915789) (lf 1008900885470511148) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 8265006135112823734324) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 936856485035114564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989886728839174) (lf 3359067) (lf 129749620293640) (lf 1188989886728839174)) (node (lf 30239992635415) (lf 963875879145463872) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711868617) (lf 7084333436405832597532) (lf 16711868617) (lf 16711868617)) (node (lf 925801) (lf 9372063014101892137072) (lf 925801) (lf 925801))) (node (node (lf 33537050976269) (lf 11677319203) (lf 9002902910864219226148) (lf 33537050976269)) (node (lf 9298023808193998979228) (lf 1135024764781297750) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587351) (lf 9297942731852075089960) (lf 17114587351) (lf 17114587351)) (node (lf 136905775538359) (lf 1130537656284774412) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707362447522) (lf 107212987547678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 139648580960286) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 8855301941074556616748) (lf 7449927719) (lf 7449927719)) (node (lf 8523849841) (lf 936838887815544859) (lf 8523849841) (lf 8523849841))) (node (node (lf 61026049777679) (lf 864786790463569966) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 138550679928886) (lf 61029271330887) (lf 61029271330887)) (node (lf 110016824881924623630630956) (lf 9150449851752004452406) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309861) (lf 1044943973456347206) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1130538760359821392) (lf 1597573)) (node (lf 7583834157) (lf 1135002771931029550) (lf 7583834157) (lf 7583834157)) (node (lf 12396716465226540220488) (lf 13690847308) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 9150548936441364922432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774704907278172292) (lf 3309929) (lf 6125057699778824273932) (lf 774704907278172292)) (node (lf 66524816023605) (lf 1117002666804314179) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 7084306415907579953182) (lf 2056413) (lf 2056413)) (node (lf 9224480056519836713138) (lf 137999849668616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581213) (lf 14228414548) (lf 1044942872669356088) (lf 1581213)) (node (lf 17114325167) (lf 1144046257687216240) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9371810772940340330536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440393833) (lf 1098963530759962638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112224777) (lf 107213658636328) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 109962706092076) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642281) (lf 7896026214343152943150) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 1062940781927301158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1130538762238869612) (lf 2483134469)) (node (lf 1482805) (lf 1116991674574110772) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 123159530176596) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735783) (lf 1080973869248528456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95667109314694) (lf 3277175) (lf 891820483057057812) (lf 95667109314694)) (node (lf 1564843) (lf 1144026466477916236) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 7896071241543333707806) (lf 6510321693) (lf 6510321693)) (node (lf 139104933028069) (lf 138005084798984) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274378863047984037892) (lf 16913031292) (lf 9002947964452679057476) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 98966515908636) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 963862685006020648) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 138004682096660) (lf 1040507) (lf 1040507))) (node (node (lf 15772000427) (lf 810742495423397932) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 116559910174766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 9298077843139431333934) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 138004279394360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 891802890870751240) (lf 4764852231)) (node (lf 134153036538034) (lf 1080971125167358006) (lf 134153036538034) (lf 134153036538034)) (node (lf 12617996332616565440534) (lf 139654083887216) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7584211049) (lf 9150593983432754987092) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256777031044682629126) (lf 3342721) (lf 747687701855387684) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 1080980466318344259) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 7379472340983537303592) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 69827109511283) (lf 891797947766325260) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88858040197222780681601030) (lf 774708756708950046) (lf 9076897092324469669996) (lf 88858040197222780681601030)) (node (lf 47834057990151) (lf 98966650126366) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 9372026945722454507560) (lf 15906676933) (lf 15906676933)) (node (lf 2089087) (lf 129752774836246) (lf 2089087) (lf 2089087))) (node (node (lf 846771849111306380) (lf 1080971124496269356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 136351522422836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 7527172400960118521908) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 1062957274601717828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 936856480001851400) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 1080969471201927232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950549) (lf 9371729701549977747484) (lf 16711950549) (lf 16711950549)) (node (lf 132507192107217) (lf 85221547401228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663780156267462668) (lf 12080021539) (lf 9002947946860493013028) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1080987063388209219) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 7822230227550390878248) (lf 1843297) (lf 1843297)) (node (lf 136905775440087) (lf 85221680791566) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1384489) (lf 1008893184392585246) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 100066832859176) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118569510) (lf 8265042159511796252716) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8523817057) (lf 1044925283906158628) (lf 8523817057) (lf 8523817057))) (node (node (lf 131403384971407) (lf 900815587818102830) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 12885540928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 8855401025763917086774) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227943) (lf 1071965573368102982) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1130534363923857512) (lf 1597575)) (node (lf 1369155863667130412) (lf 1144009971319988270) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 132506252353737) (lf 131955086458956) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 9150593972437638709312) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 1044912086343680012) (lf 7527046286980775231620)) (node (lf 11511308765289750364200) (lf 1144024269602144328) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2056415) (lf 7379472335485979164702) (lf 2056415) (lf 2056415)) (node (lf 68727597867061) (lf 138001863180296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 123158188507292) (lf 14362894422) (lf 1098987168514752568) (lf 123158188507292)) (node (lf 12953567420) (lf 1135043453861691459) (lf 12953567420) (lf 12953567420)) (node (lf 1876163) (lf 7896107275837910876200) (lf 1876163) (lf 1876163)) (node (lf 66528440295481) (lf 10402332692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57728185999369) (lf 1080971124227833896) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 117659287601196) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 7822284274044454305838) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227907) (lf 1098969578946330662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1130538762373087342) (lf 4630814725)) (node (lf 64324987412501) (lf 1144013269854871604) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 139652204838996) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203773452463) (lf 9150593976835685220424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 3187075) (lf 1108015258624950292) (lf 1204243)) (node (lf 1466523) (lf 117653516173379) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 8855337962174994251806) (lf 8389369933) (lf 8389369933)) (node (lf 136905641205941) (lf 1130481581190922252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125905692598437) (lf 734173611149213724) (lf 8560226107782356140102) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 112160655638556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1144006672785195048) (lf 7047258149) (lf 7047258149)) (node (lf 2089211) (lf 138005219033108) (lf 2089211) (lf 2089211))) (node (node (lf 1417261) (lf 900827139401121836) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 136351119769646) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 9298113871936450363438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162383) (lf 138004682096696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 891803990382395400) (lf 11208351879)) (node (lf 1499191) (lf 1135007172595253302) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 6420178592157042720796) (lf 14967038151) (lf 14967038151)) (node (lf 7584211025) (lf 9372026971011221946454) (lf 7584211025) (lf 7584211025))) (node (node (lf 253979) (lf 10603749406) (lf 936838887815708708) (lf 253979)) (node (lf 12953559197) (lf 1135023667417153620) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 6641611585233067819048) (lf 8523620447) (lf 8523620447)) (node (lf 69826975260727) (lf 1130517865075179532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811120685952352403462) (lf 783713201077731358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 112160789856286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 6641611587432091074604) (lf 15369543845) (lf 15369543845)) (node (lf 140204310257855) (lf 135250333057046) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8707709974640019669132) (lf 1135014320024813612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 109963377180726) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 8855355988668131672116) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440927) (lf 1098986071620747332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 936857579513495560) (lf 13624254603)) (node (lf 1107989974220161190) (lf 1135012670153392192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040021) (lf 7822284264148849655836) (lf 2040021) (lf 2040021)) (node (lf 132507124990184) (lf 138005084799003) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551816850382935736334) (lf 12214362166) (lf 882796790993584166) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 1135030262339436640) (lf 8523341879) (lf 8523341879)) (node (lf 1843409) (lf 7527091329569755938856) (lf 1843409) (lf 1843409)) (node (lf 140204310421687) (lf 78073580421134) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112241189) (lf 1134996726899245086) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 11274928168) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 7822338316140471222316) (lf 15638257831) (lf 15638257831)) (node (lf 8523620417) (lf 1107975678689460260) (lf 8523620417) (lf 8523620417))) (node (node (lf 1071961176664260774) (lf 918841538044854318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 131954281152576) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 9298276005921082507318) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244331) (lf 1107994370387132486) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1062963871671484496) (lf 90119)) (node (lf 3154485289) (lf 1008901980485607470) (lf 3154485289) (lf 3154485289)) (node (lf 62127843434569) (lf 13422411848) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 7822338327135587500096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 1062963868517138440) (lf 9887652997285959254020)) (node (lf 35737953558581) (lf 1144021520621748288) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867253227720) (lf 1080949679992717340) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1990771) (lf 137998238859272) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 13690830883) (lf 7674728331454972461094) (lf 999903581552459918)) (node (lf 12953575599) (lf 1144037463741677664) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 9297978760649094119464) (lf 827427) (lf 827427)) (node (lf 9372063017957968363702) (lf 1130517865209397262) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 57728185999399) (lf 878296496611885096) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399367) (lf 136350717116456) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 1080958476085739564) (lf 16577781927) (lf 16577781927)) (node (lf 8389533761) (lf 891803996086911014) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 1071986464089030764) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 918841538447507508) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 14362001486) (lf 5839167571) (lf 5839167571)) (node (lf 69826438094895) (lf 9372026958916594040896) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 3309935) (lf 7305649321597894688782) (lf 43433863667727)) (node (lf 94905178124558540946620442) (lf 963882476215304259) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 7527055295275178770462) (lf 2056395) (lf 2056395)) (node (lf 112434676557187077582389300) (lf 127553751547912) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1351843) (lf 16107044931) (lf 1108015258624950328) (lf 1351843)) (node (lf 1614019) (lf 1144052854756982908) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9371846801737359360040) (lf 1892515) (lf 1892515)) (node (lf 136905775554793) (lf 114359611818004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127554691580068) (lf 1144006675268616232) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 9371810776238875213870) (lf 132506789404841) (lf 132506789404841)) (node (lf 3514795) (lf 138001863180344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3375437) (lf 91262015422472) (lf 1105927)) (node (lf 93089501971846011145191444) (lf 918834390481076278) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 139652339056726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144046262788341934) (lf 1144026463994495052) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10182836931262867980292) (lf 3506557) (lf 891820483057057814) (lf 10182836931262867980292)) (node (lf 9224227824150015983770) (lf 138546787237955) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1080950779504345118) (lf 15101304989) (lf 15101304989)) (node (lf 9298276040563618513108) (lf 738675560435449868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6641602578041397330052) (lf 954852741669879836) (lf 9076843028238220197958) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 131951865233436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 9371909852132142661672) (lf 7852564517) (lf 7852564517)) (node (lf 114852565098911132447113276) (lf 107762541953046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7315234853) (lf 107213927071788) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 109963242962996) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 9372080992216517935150) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162391) (lf 891820488761327684) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989884648439812) (lf 3408215) (lf 108856349229064) (lf 1188989884648439812)) (node (lf 31339772698647) (lf 918839882200670272) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150857) (lf 9297915703657241051164) (lf 14430150857) (lf 14430150857)) (node (lf 925805) (lf 9372063005305799114848) (lf 925805) (lf 925805))) (node (node (lf 1269907) (lf 11544059948) (lf 7674737337554715590692) (lf 1269907)) (node (lf 12684992669) (lf 1080981565829988419) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 783718699374067752) (lf 6375989279) (lf 6375989279)) (node (lf 113039213249465437307715638) (lf 1071941932861472780) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 127004935774343) (lf 918823944785068062) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 131951999451166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 9297969755648862617644) (lf 7047274535) (lf 7047274535)) (node (lf 1148555359906676926) (lf 891802896575283236) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7449468967) (lf 810743594935025710) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806735) (lf 123157516910646) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 7527136373262611120182) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195173) (lf 936857584546742342) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1098992668690514000) (lf 1138821)) (node (lf 7583686697) (lf 1116988376039227438) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192781) (lf 136352864600136) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1144019866924728384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093893) (lf 3211625) (lf 1108013059601661960) (lf 112710479093893)) (node (lf 66524816023607) (lf 109964249645128) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 9371909845535072895004) (lf 1827037) (lf 1827037)) (node (lf 16443662515) (lf 16844505096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1581215) (lf 639043) (lf 9076897053841562697766) (lf 1581215)) (node (lf 12819292319) (lf 1135039058432458864) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 8855301938875533361192) (lf 843811) (lf 843811)) (node (lf 9372058511608756486326) (lf 1130533258372415502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7046766629) (lf 900827139132686376) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035269) (lf 98967589650476) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 7084369475098456277038) (lf 62129454227529) (lf 62129454227529)) (node (lf 8120967233) (lf 1130517866820010022) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 1108015258624950299) (lf 2483101701)) (node (lf 12282388627) (lf 963869282075697204) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 16912449614) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332299202606) (lf 918844280381472840) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 96217938911367) (lf 3277173) (lf 8781587005880947834894) (lf 96217938911367)) (node (lf 1548443) (lf 1117004865827602499) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 9371729702649489375262) (lf 6510321749) (lf 6510321749)) (node (lf 136905641320629) (lf 130852286480392) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351717) (lf 16644595832) (lf 9076689904751377694788) (lf 1351717)) (node (lf 1613893) (lf 92369446043676) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9150503887250951602216) (lf 1990851) (lf 1990851)) (node (lf 136905708437736) (lf 129752774836244) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 90068884478223274941366282) (lf 783720897659125804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 109962840309806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 9371846805035894243374) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227913) (lf 114359611818040) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 127550328324104) (lf 4764803079)) (node (lf 134702322573477) (lf 963877534855512118) (lf 134702322573477) (lf 134702322573477)) (node (lf 52232641372183) (lf 139653010145376) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211053) (lf 9298276018015710412876) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832446984211) (lf 3473791) (lf 1044943972181000214) (lf 47832446984211)) (node (lf 4094074925) (lf 963886874261880899) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 6420241649148895789096) (lf 16980353229) (lf 16980353229)) (node (lf 9298262528114529304756) (lf 76974068793356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113556504708) (lf 1134996726765027356) (lf 9076861048134287851600) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 92369580261406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9371954888128416448552) (lf 15638241477) (lf 15638241477)) (node (lf 1139548161054572732) (lf 114359611818006) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 90673421238057828838834188) (lf 1008900880973979692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 8855301945472603127860) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391773) (lf 1130517868833275972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989886728839172) (lf 3391835) (lf 134148203675656) (lf 1188989886728839172)) (node (lf 34638307581975) (lf 1008911880586788928) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761481) (lf 7822203199355556839452) (lf 1761481) (lf 1761481)) (node (lf 7584161873) (lf 9372081028500401651824) (lf 7584161873) (lf 7584161873))) (node (node (lf 51129237020685) (lf 11678277678) (lf 8560226089090658467876) (lf 51129237020685)) (node (lf 1564735) (lf 1135024762163740739) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9371729708147047514152) (lf 14967038111) (lf 14967038111)) (node (lf 140204444672231) (lf 1107970729880502284) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8486285992611741450374) (lf 954852741804097566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 94569274638376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 7527172396562072010796) (lf 7986798663) (lf 7986798663)) (node (lf 8523849825) (lf 936838892849070116) (lf 8523849825) (lf 8523849825))) (node (node (lf 91277957943849737030778894) (lf 878307492130979886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 139650191573046) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016382146554406048989228) (lf 9371810780636921724982) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326245) (lf 1130531063107223622) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1062977065811017832) (lf 1138823)) (node (lf 1369129474180087848) (lf 1135014320159031342) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12396716473473078771784) (lf 116561923440716) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007367613317292) (lf 9298122889031309770816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918820095354028164) (lf 3342697) (lf 7305649320498383061004) (lf 918820095354028164)) (node (lf 66524279119913) (lf 1135017065582231619) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810587) (lf 8855193846986918133790) (lf 1810587) (lf 1810587)) (node (lf 2007157) (lf 10402332680) (lf 2007157) (lf 2007157))) (node (node (lf 1843357) (lf 14227767363) (lf 1098986069003108408) (lf 1843357)) (node (lf 17114325151) (lf 1144046255204073539) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 7527172394363048755240) (lf 1892581) (lf 1892581)) (node (lf 66528440393785) (lf 1107970730014720014) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825541129) (lf 954870334661230632) (lf 3825541129) (lf 3825541129)) (node (lf 5302231115) (lf 112161729380396) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 9150404811357684154414) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3187075) (lf 1130533259983028262) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1099009161364930670) (lf 4630618117)) (node (lf 31339638579237) (lf 1116991671687995444) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 131955623329876) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 1117002666804363336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95668115988618) (lf 3309943) (lf 936857579513495572) (lf 95668115988618)) (node (lf 1564827) (lf 1144026463994478659) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 8855301933377975222302) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028053) (lf 135250333057032) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88255274414891845003001860) (lf 17046986878) (lf 9076734940747651481668) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 100066027552796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1080956277062484008) (lf 7315726437) (lf 7315726437)) (node (lf 1007731) (lf 134150821412884) (lf 1007731) (lf 1007731))) (node (node (lf 11745452171) (lf 819749701120606252) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 117659421818926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803241) (lf 1080959575597367342) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 129752774836280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 936838887815544840) (lf 2617434119)) (node (lf 134152566751396) (lf 1116992774085738550) (lf 134152566751396) (lf 134152566751396)) (node (lf 12618104422856248672278) (lf 138555109113976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129856913489) (lf 9298167936022699835476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044238822162438) (lf 10940022812) (lf 7674593222366639472676) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 1117009266760155220) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 7527046293573482151976) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 1130512367516958732) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811120685952419553314) (lf 878296495940796446) (lf 9076897093423981297774) (lf 88859811120685952419553314)) (node (lf 98530627489893313900199942) (lf 100066161770526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 9298275998224501112872) (lf 15906676901) (lf 15906676901)) (node (lf 8523800687) (lf 138004547862550) (lf 8523800687) (lf 8523800687))) (node (node (lf 1062952877763674276) (lf 1116987276527599660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 7822320306140008218676) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 1130533261996294212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3539291) (lf 1044942872669356040) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 1080971125838446656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843413) (lf 7896026204447548293148) (lf 1843413) (lf 1843413)) (node (lf 132507192074449) (lf 90170356359204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990895282651873420) (lf 12080930868) (lf 9076734923155465437220) (lf 990895282651873420)) (node (lf 8523358271) (lf 1080987068958376032) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 8855247895680004816936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 738675560569667598) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 2751782949) (lf 1080950779504255006) (lf 2751782949) (lf 2751782949)) (node (lf 57729259986953) (lf 105564391079976) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8855337969871575646252) (lf 16040927463) (lf 16040927463)) (node (lf 8523817025) (lf 1062939682415673380) (lf 8523817025) (lf 8523817025))) (node (node (lf 131404458746023) (lf 918829986595848227) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 116561118134336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 9371909859828724056118) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260711) (lf 1130534361642156102) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1099005862830047336) (lf 1204363)) (node (lf 1369155863667130408) (lf 819754099167117364) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 123159329734856) (lf 136353133035596) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 9298167925027583557696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707908) (lf 3309933) (lf 1098955282677432332) (lf 918828892453707908)) (node (lf 11511308769138242404392) (lf 112155421147203) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826971) (lf 7527046288075924013086) (lf 1826971) (lf 1826971)) (node (lf 66528305913909) (lf 108862053597192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 15033720928) (lf 1107994367903711288) (lf 303139)) (node (lf 565315) (lf 1135043458626453624) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 8265042157312772997160) (lf 1876131) (lf 1876131)) (node (lf 8121131113) (lf 16844783636) (lf 8121131113) (lf 8121131113))) (node (node (lf 128104447402149) (lf 1116985077504344104) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 123156845821996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205487591464) (lf 7896071250339426730030) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260675) (lf 1130537658029604902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 1130538762775740532) (lf 11074117765)) (node (lf 31339638464533) (lf 1144021519816441908) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 123159664394326) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144046262788374758) (lf 9298167929425630068808) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 3219847) (lf 936838887815544854) (lf 1543675923)) (node (lf 2056371) (lf 131948912164931) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 9298059819944828796958) (lf 6241755165) (lf 6241755165)) (node (lf 136905641074869) (lf 85221546557452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517145063557) (lf 783712100156727324) (lf 8707800060372300988486) (lf 99517145063557)) (node (lf 117111747322053) (lf 10469621788) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 8855392010868080934952) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 90170355646486) (lf 2056435) (lf 2056435))) (node (node (lf 3020251173) (lf 918828887084204067) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 138550143057966) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 9150548926545760272430) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211535) (lf 134150821412920) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 936839987327189000) (lf 13355835527)) (node (lf 31339772796951) (lf 1135007169977540662) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577716439) (lf 8855148809891132719132) (lf 16577716439) (lf 16577716439)) (node (lf 7584194665) (lf 9150666047623862812768) (lf 7584194665) (lf 7584194665))) (node (node (lf 221203) (lf 13087522846) (lf 1044925280483213348) (lf 221203)) (node (lf 16980123837) (lf 1144030864524427348) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 6715398561528040243240) (lf 6510338079) (lf 6510338079)) (node (lf 65428660084791) (lf 1044920335097200652) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100617059377319) (lf 810737553727979550) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 10603839518) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7527055302971760164908) (lf 1892455) (lf 1892455)) (node (lf 140203773386943) (lf 138005219033110) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1062952877763625100) (lf 1144008874291871788) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806795) (lf 112162400469046) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792478797) (lf 8265096207105371308084) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473695) (lf 1130537660042870852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476787339) (lf 3473761) (lf 1044943972181000200) (lf 11476787339)) (node (lf 135252682399922) (lf 1135012667535679552) (lf 135252682399922) (lf 135252682399922)) (node (lf 16711950537) (lf 9298023790048298139676) (lf 16711950537) (lf 16711950537)) (node (lf 1085498367919587536) (lf 135250333098102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 936839987327336486) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 1135030259721961539) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 7822239234749645635624) (lf 843877) (lf 843877)) (node (lf 140204310323415) (lf 882790748645785614) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825541159) (lf 1134993975838007326) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874249) (lf 116559507521576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 8265060173910305767468) (lf 16577847527) (lf 16577847527)) (node (lf 8389599345) (lf 91269867438118) (lf 8389599345) (lf 8389599345))) (node (node (lf 1071952929991475342) (lf 954858789453594670) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 136352327729216) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 9372062982216054931510) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457325) (lf 1107994368239648838) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548871) (lf 3309873) (lf 1130533262801600592) (lf 548871)) (node (lf 4362461229) (lf 1008913530592428078) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192783) (lf 117661166649416) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 7896125303430559924288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 1098992666072973320) (lf 9887797112474035109892)) (node (lf 31339772813353) (lf 918844280247222307) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 8855392004271011168284) (lf 761931) (lf 761931)) (node (lf 7986913395) (lf 10402037768) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302685) (lf 13690830915) (lf 7674737338654227218470) (lf 1302685)) (node (lf 12953575583) (lf 1117024659922944112) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 9371765736944066543656) (lf 876647) (lf 876647)) (node (lf 9372063017957968232630) (lf 1044920335231418382) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57727112241161) (lf 783718705078321192) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 138549740404776) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 8855401020266358947884) (lf 15503777959) (lf 15503777959)) (node (lf 8389402689) (lf 891803993939427366) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1130534364192292972) (lf 1089541)) (node (lf 12282405043) (lf 98961281540148) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 15033172046) (lf 5704933395) (lf 5704933395)) (node (lf 110621361578709332567834670) (lf 9298276011418640646208) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 7674584203072756809742) (lf 9961448981879698046982)) (node (lf 1564861) (lf 1008918473160097859) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 7822203200455068467230) (lf 1663131) (lf 1663131)) (node (lf 112434528969722038816768052) (lf 138004279394312) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1368227) (lf 16107724912) (lf 7674737355146901635140) (lf 1368227)) (node (lf 1630403) (lf 1144052852273938499) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 7822338313941447966760) (lf 1990891) (lf 1990891)) (node (lf 16712130805) (lf 138002668584980) (lf 16712130805) (lf 16712130805))) (node (node (lf 15570641062) (lf 1144021519011135528) (lf 15570641062) (lf 15570641062)) (node (lf 44535388872717) (lf 98967723868206) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 900815588220796974) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 108862053597240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 107756703105032) (lf 1006706695)) (node (lf 93091568025198314593337380) (lf 100060793167926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 8855392030659290234956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645083369476) (lf 3539325) (lf 936856480001851414) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 138551552344142) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1134993975838097438) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618513076) (lf 747682759690207244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113757855906) (lf 1008895937198424092) (lf 9076861042636729712710) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 136349911810076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 8855446054063609479208) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527069) (lf 138001863180310) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4094009357) (lf 954857684640227372) (lf 4094009357) (lf 4094009357)) (node (lf 130306960662733) (lf 112162266251316) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 8264961099116549947444) (lf 1925227) (lf 1925227)) (node (lf 3277079) (lf 891820486613844036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 114354578456584) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 105558351306816) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761493) (lf 7527046286976412385308) (lf 1761493) (lf 1761493)) (node (lf 7584194641) (lf 9372081019704308629600) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269899) (lf 11543273516) (lf 8560181053094384680996) (lf 1269899)) (node (lf 16980091053) (lf 1117010366271782998) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 7895990182247599030312) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672243) (lf 1130534357749841932) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100617059360903) (lf 918821190502998046) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 136350046027806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 9371756731943835041836) (lf 7986864231) (lf 7986864231)) (node (lf 9408965512754617893054) (lf 891802894427799588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228243471) (lf 819750800632234030) (lf 4228243471) (lf 4228243471)) (node (lf 61028197556295) (lf 131953610063926) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 864791189248278582) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227941) (lf 1130517868967493702) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1130537660848177232) (lf 1204357)) (node (lf 7583834159) (lf 1116988373153112110) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192777) (lf 138551887888456) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 9298113881832055013440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 3228009) (lf 1108015258624950280) (lf 112711552835717)) (node (lf 66524279136297) (lf 963880284506996808) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810643) (lf 9372062967922403770396) (lf 1810643) (lf 1810643)) (node (lf 16577880275) (lf 90170355646472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1843359) (lf 1597518) (lf 891820483057057848) (lf 1843359)) (node (lf 17114325175) (lf 1135039055815114819) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 9150449844055423057960) (lf 942147) (lf 942147)) (node (lf 2039929) (lf 1071941932995690510) (lf 2039929) (lf 2039929))) (node (node (lf 31338833158153) (lf 918826688060915747) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012101) (lf 100067101294636) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 7379517380278345973806) (lf 66527500738633) (lf 66527500738633)) (node (lf 7584096321) (lf 1044926383417786406) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1108015261108060268) (lf 4630585349)) (node (lf 16308953267) (lf 1008905283517022260) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 17046683726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735787) (lf 8855355999663247949896) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783713206178758790) (lf 3162487) (lf 9076861011850404134926) (lf 783713206178758790)) (node (lf 2056381) (lf 1117004870861127756) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 7084360459103108497438) (lf 6510321741) (lf 6510321741)) (node (lf 139104664576213) (lf 138004682096648) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29140078370853) (lf 16912769148) (lf 8560226106682844512324) (lf 29140078370853)) (node (lf 46734412161093) (lf 94568469331996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 9298077839840896450600) (lf 1990819) (lf 1990819)) (node (lf 2056315) (lf 138004547862548) (lf 2056315) (lf 2056315))) (node (node (lf 11745468587) (lf 878297596391964716) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 112161863598126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 7822338317239982850094) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260681) (lf 138002668585016) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 747687700647411720) (lf 1543626759)) (node (lf 103366241173668) (lf 1080963977066709046) (lf 103366241173668) (lf 103366241173668)) (node (lf 65426780905495) (lf 136355548954736) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 1117024657037197390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 3506559) (lf 1044949469739221014) (lf 47832447049751)) (node (lf 4094074909) (lf 1008922875703066708) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 6641602578033813061672) (lf 14832738461) (lf 14832738461)) (node (lf 9298276040562678857908) (lf 137998104985612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368103) (lf 1144003926019784732) (lf 9076861061328427384936) (lf 1368103)) (node (lf 1630279) (lf 94568603549726) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9150666016837537234984) (lf 15638241445) (lf 15638241445)) (node (lf 1139548160517701820) (lf 127553751547926) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95119232770189) (lf 1080958479508570156) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 9298023803242437673012) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 1044942876092203076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3440987) (lf 135247849521160) (lf 1138699)) (node (lf 65424633159703) (lf 1008911876090257472) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040023) (lf 7895990175650529263644) (lf 2040023) (lf 2040023)) (node (lf 925777) (lf 9372081032898448162936) (lf 925777) (lf 925777))) (node (node (lf 10478164998020038606868) (lf 11677491246) (lf 8707800041680603316260) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 1144031966183538774) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 7379508369780556333096) (lf 17114587295) (lf 17114587295)) (node (lf 140204444672215) (lf 1130538755796418572) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8486322021408760414342) (lf 954849988058832926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 95668786282536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 900814488709169196) (lf 7986798631) (lf 7986798631)) (node (lf 8523849793) (lf 936838890701586468) (lf 8523849793) (lf 8523849793))) (node (node (lf 96218744414351) (lf 900815587817930787) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 109964048269376) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1135007169977630774) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162407) (lf 1062958374113345606) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1130533264412213352) (lf 1204359)) (node (lf 11216124835161132335144) (lf 1144009971319816227) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 132505178579145) (lf 117661435084876) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 9371909865326282195008) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3539307) (lf 7674584201973245181964) (lf 918828891447050372)) (node (lf 11511056563710617616424) (lf 1135017070347386952) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827027) (lf 9297915704756752678942) (lf 1827027) (lf 1827027)) (node (lf 68727329415253) (lf 16844783624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075613) (lf 14228676692) (lf 936857579513495608) (lf 15101075613)) (node (lf 1581121) (lf 1144046259834699888) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 900812289685913640) (lf 1925349) (lf 1925349)) (node (lf 8121147497) (lf 90170355646484) (lf 8121147497) (lf 8121147497))) (node (node (lf 7046897705) (lf 1008898686447255592) (lf 7046897705) (lf 7046897705)) (node (lf 5302214667) (lf 11543363628) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487820840) (lf 9297978763947629002798) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195139) (lf 1071947981182058534) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 1130537662861443182) (lf 2483200005)) (node (lf 31339638579221) (lf 1135006073083625524) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 136353669906516) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 1135017065582280776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95668115988614) (lf 3342711) (lf 1044943972181000212) (lf 95668115988614)) (node (lf 2056383) (lf 1144026468625399884) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 9150449838557864919070) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028021) (lf 138005219033096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517413531813) (lf 17046683715) (lf 9076843027138708570180) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 105563585773596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1116985074618318888) (lf 7852597349) (lf 7852597349)) (node (lf 1007723) (lf 138005084798996) (lf 1007723) (lf 1007723))) (node (node (lf 15772016811) (lf 864785690951942188) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 123156980039726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 1116988373153202222) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195149) (lf 138004547862584) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 1062939679260966920) (lf 4764917767)) (node (lf 1098981675319574692) (lf 1116992771199623222) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 139654620758136) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211049) (lf 9150666042126304673878) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269787) (lf 10469531676) (lf 8560036937906308562980) (lf 1269787)) (node (lf 12953559221) (lf 1117009263874179139) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 774711500119310376) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 936833944040112140) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88859811084653856798556166) (lf 783713199668355102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 105563719991326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 9372062974519473537064) (lf 16443547845) (lf 16443547845)) (node (lf 115457101795695841518534718) (lf 130852286480406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1062944631225090188) (lf 1116987273641484332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 7896107282434980642868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359007) (lf 1071964473856475204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 1098986069003108360) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 1116998268757762112) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711852233) (lf 9150404801462079504412) (lf 16711852233) (lf 16711852233)) (node (lf 132507057856721) (lf 127553751703656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 13087703092) (lf 9076861023945032040484) (lf 1302559)) (node (lf 4228309039) (lf 1117015863829921888) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 7084369471799921393704) (lf 1843423) (lf 1843423)) (node (lf 136905775308983) (lf 747682759824424974) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31338833174565) (lf 1116982328389730334) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 109962437656616) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 9298059827641410191404) (lf 16577798375) (lf 16577798375)) (node (lf 8523751521) (lf 1071946881670430756) (lf 8523751521) (lf 8523751521))) (node (node (lf 131403384938639) (lf 918829992434565166) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 117660629778496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 9150593966940080570422) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309863) (lf 1098987171132375110) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1130537662458789992) (lf 1335435)) (node (lf 1369155863667114024) (lf 819754092724666420) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 131955422757064) (lf 138552156323916) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856700463) (lf 9371954901322555981888) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 3162479) (lf 8560181039900245147660) (lf 1171471)) (node (lf 11511308769138242388008) (lf 112163272900684) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1728715) (lf 8855211861385427648542) (lf 1728715) (lf 1728715)) (node (lf 68727329300533) (lf 138001997414408) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 15033172035) (lf 1044949469739221048) (lf 319523)) (node (lf 581699) (lf 1144050655733727352) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8855337967672552390696) (lf 1925351) (lf 1925351)) (node (lf 8121131065) (lf 107762541953044) (lf 8121131065) (lf 8121131065))) (node (node (lf 11342758052) (lf 1116999921246863400) (lf 11342758052) (lf 11342758052)) (node (lf 1679437) (lf 131952938975276) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 8855301942174068244526) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 1107976778201088038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 108856348934152) (lf 13221601413)) (node (lf 64325255864357) (lf 864791188510081078) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916741) (lf 131955757547606) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017710) (lf 9372026963314640552008) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465171) (lf 3375485) (lf 891803990382395414) (lf 29139004465171)) (node (lf 1400987) (lf 131954482479182) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 8855355976573503766558) (lf 8389369885) (lf 8389369885)) (node (lf 139104664461525) (lf 76974068498444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229469349) (lf 783715955829489692) (lf 9002947965552190685254) (lf 125906229469349)) (node (lf 112713432342661) (lf 116558702215196) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9298113868637915480104) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 91269867290646) (lf 2056427) (lf 2056427))) (node (node (lf 3020251149) (lf 918828892922937388) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871693) (lf 139649654702126) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855486620552901755048) (lf 9150666020136072118318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244303) (lf 138005084799032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 1044926379994693640) (lf 13356032135)) (node (lf 65424767508531) (lf 1144014371850010678) (lf 65424767508531) (lf 65424767508531)) (node (lf 16577650887) (lf 6420223628153316507676) (lf 16577650887) (lf 16577650887)) (node (lf 62129722695761) (lf 9298240000213807661152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 221195) (lf 11274616867) (lf 1062939679261130788) (lf 221195)) (node (lf 12685058221) (lf 1144030862041055299) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 7084333443002902364200) (lf 6376054863) (lf 6376054863)) (node (lf 69826975031351) (lf 1130531059214909452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96218610196615) (lf 810734798842003486) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 116558836432926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 7379508371979579588652) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678942) (lf 747687708499165220) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1433647) (lf 1144008871808360492) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 12214452278) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478765) (lf 9150593965840568942644) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490079) (lf 1107993270875504708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3514795) (lf 1098987168514752520) (lf 1155085)) (node (lf 135252212596902) (lf 1135014321366990912) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843401) (lf 7527172387765978988572) (lf 1843401) (lf 1843401)) (node (lf 132507124990160) (lf 85221546491912) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10551960982613777399830) (lf 12885450816) (lf 1044926379994841126) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 1135030264486920288) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 7896026211044618059816) (lf 876645) (lf 876645)) (node (lf 140204310323383) (lf 1130511268139532302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2751782921) (lf 1144003926154002462) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 117659019165736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9150503889449974857772) (lf 16040911047) (lf 16040911047)) (node (lf 8389599329) (lf 137999849816102) (lf 8389599329) (lf 8389599329))) (node (node (lf 1071961176664260750) (lf 954858784151855150) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 138551351017536) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 900825483825446976) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 1130538759688732742) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p35276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c410825b2532436a94dc48b10da230c43d84f490a3034400480f700de028c05c90a6904315ec093817103be436c332870b86320872135c04d2526019c3d9882710820c7c135844da1ea09b693c90bc84d715c408f804d0e5242f403587b104d621dc12d87f702b109ae2bb8571023e0c7c7b78f6b0f561ecc3d8929b117a209c43b8649110622ac42088d30fee48dc1ac92a102b2055c223844d0d0a1a24135826d03c607840f2870b0a2643cc3a985cb07ea21443a188a70d4a1e4441082c705494a7608f826502b24a743f752a383c6055a950c31f023e15c40ac835904b6111c384529f83be02e294dc571023e0c7c3d587b30f6222f44138877110621043fb835902ae111c0ef929b0e114a7645d87a900d54a6e29386850c82144c2e490f0a5330c6414e527fa4fe1fe2933c2650e4209048fc9266a52f002c00d855708860d2a94ac7a900d14a4e01590b0a52321dc3fb528f8a6a166a946d20511154a2e0f28156a513090406352878e0a18e4298528580be4672941c6890aae14c241ed279107a0352322c3250c894a061379266a4ff209c44a8596a4fb0da41c0859b0a72438a93dc02d0052425a41ed261107949e62b6844f06b149de92a804d24eb224c034828190ee1ec213fc27f05620a02939c54b0e561702938c04f00e200228fdc11d23f549be362822b0c29499e08f9266a4db077c05b526b823e099c0c2815924361672934c7630c8d1efe45887bea4cf159402a815886bf0c9c1af5265823e02f4132815924c703543fa926191461f1a12cc05d06c5095612c82a904a9460602f9180a4bf117c1af525d871a15342dd525ba4b61e1c3bd8d58a4b7352c3b78d4ca4b3124c246830f0ec51b3e37891ce8d93049401e81448c2b1b3c28c86c88c23185428b8610a4af0abc15387648ffb229c3fe52558ac6166a929c55b0299494603b8092a49f1a24363524d861609e20e5c827112904ce08e8033039604ca925c6890d951c1e38385210e154926182884c904b0a944148824902722e440941b183aa07740d88094a48f01dc04a524581ce038404a442b88561a4a921c8bd1155490603b80b0a47f04a40d88024a47b0d5c41b806aa477013490a523984ce056291bc57106af0c7c1ab523580de02ca919c31f00b20d62456c8a3115948c611382c4a45f0ab415f81d2a45b049c2c08530a457012c0269108a453190c3d4521386e6484a913c1e317612f2e9138bd50d322f2a913c69b0d3a30e2912c0670fcb1f94911c8bd0f55488644788059162201290fc599243b055c90dc6431115486645d8800a42748349098066a42f48144295215863e0d5c0338837906e484e45d87a8a387005c8e1521186fa0dc474f485d91722172907c5310e7a1a3c254520d863e047c3f7883702b21b641ac520b871e16ea904c5750b79481e18e8336a40b22ec41b5203892a129c1e85201823a04ca8ffc1f90c811a2e39e868aa3fb0c7429c8377066d1a2e34584a8a3f708f429d8037026947e614d87ef117620528fbc6c30e9913b62768104813b13bc18a876481330264006809ca3eb131c19e83d0a3e71cec27587010ec547c606d82fd014a04028f7c5b3082e1a0a8f6c73b0dce1d8a8f5c6bf0d5e14c23a7c73b061213a43b1857d05ba130c3a785cf23c10ede27491e887630ec424383b6a3d31cec1848764a3cf11548f2c7a10fb5478e266874ea3c31ce43a6874f0d12154429851df8f561e6600487990f2d477639d86e70ec6125c34951db86261d9a8ecc54d0689475e2a7819d0b7d475632b855f0b39474e29d8132a3a3355c2418d24a39f0c3c3b051cd88da46b28e5c57f23930e148d651c788be0d928e2c4f30235470e00e80b0a38346cc40b47678e761d9a8dfc891237b228c40c51bb864a04940208024a3730e0c3f651b7917a1f0244fc8bb113d3c467888f0f095146d62ad8041069120ce43b8832a36722f43f251b1870e1fb62bc91ac8f3f1e7c3f651af864e0d828d6c32706c546ae2c381faa33b0c9c8ce51a9849a156434686cca34f04e40125199860a0c6a3ebd1990fad0fce1f991a58f461f728d1c305232123364668850a3431cec3b24cb98f0632e28cfc73b02e216042c28766a33b161c1b1519b824e05c28ccc8cb10f121360d781fe8f4f21343d3887909e9465e1938366a32b0c9c2c38366a327049c2c38170a3230b6418d518f905e1ee645887b88f871f0c063518d919621328c5c8a30f85226e458889aa3131a2436248d1916223428c3c4c305c6461639c874ea30722f441651818b0e05ba8bfc87910c7232c431517d8f9a21ea3d1c7a310a11e863d08866a2f720cc43b87eaa2f3203445c87ce8ec31cec3b05177905a22f4446517581c6039c05851738b9e1832462c1af03f517162bb85ba8b87170c28a85c48f4b1e9446242038572080a8b8c12902560b128b0d161181545be15581faa2db1ce417386090ea145ae17788808f9b230c3e65169826e0b7c0e9480b9186202a8b3c329065612a28b2c227035e0b7c162516381b212fc077516184262e4a8afcc05014a2d62440c22304e919162ab834a8c8722ec3f740b78c86147c32240b5816a005405b47958f2a220428948cd914e23323ffc8a70ffd230646188c0a2bb232c3eb515b919e1f7e43f87de9193232c464515985be07523d2c7a50fa5455e2eb82bf0951) (ReplayFast.packedGroup 6 0x9a42279293032a42c405e80d500c61f1c45187ae82e342f4876857b024e436c035836920aa0dbc949819521c60c942a6920b0b82018c3d587b10f5222f443b88bb0f82201c3e280a306960034286825b0d3e05c2286d0bd216202f486d90ed0af60354068844701ee1434879825504822f040ae80ae814710c422190b121e602f4944406b80d6028c02f805d214e415402290d521b6060c85e8265254921462bc8850a54b047c0f180012452054a051c06b014643b2951c11f02fe4a8a6ecc6890e05375e07b80b4907b15242e786710c1d20b62b483ef06ad1f0e29386408147415487290bd0146436c0229293071e120c236847921c620b494990db063e01142bd90b1017a1f0c87a844f04d220f23e1d0b121b6375c286883121e6228c12084370f85375e858850d21e6150c21b83388a1b152c34486cb0d8a1c2411382e3049d028e85e905521ca028c86d804525261434416d0d5030601a4914844c8a1b436c2bd927321e642c412a82410a1a1ca423790f5089e375a286c71f1bb1113613292348147011485e831f02e6415494980690f66209c420927921ea1ca43d488bb0f8a1ec443b87f70f5622f43e08797105a436c00c801b216202f422680c708624a941ac835501a614342b8800921aa028c02d90a6a54b05cc0228447090a043c5ac80cf17b648d40b190d4889b1ca42bb9293063e08cc12090f30a961a242dd92a50d8e14c42f7844c80d701ac82a5181824e4602964cf6d0d0e1b8c95587f8a58f0c941a552c581521efc41d52c38a2e190290cc157043a1fbe90c87eea583152c2e052bf91761f1295ec50509fa09940ac48ab864a00fc45548b58a06140427e844f24f209a441f88b50dc53db608f8f6ca577079467652b98b9217b295bc0bd01a94ad6291852500494a8618f826f24f248d4948d291107d48360268068a38f1eac03448d3864e152401f838311570f341a448518a9a22aa14cc1df0165098e19385770712471a12fd29300d101ae876825f241a141427e829921ea098c035481b8fde22ec3d4800084c715ec131882121c9098e026829904c643d214cc72905311a9631e868d8dce14c2035d0d5009601ac3d888770fee1a940ac43378d1a0b1214cd2ad21ca013414c857b0aee435487a9293066e019a352c26721b50a66872829921ea0134131c50304c50a6614c90e48a7b19c422e4299809a14f429985050a0613f4949923b00ce1eac3d987b10f5222f4413887711761e5c42088d30fee206c40387c506b2111c14c90d502ae4a8434490f30a86438c352920a8533436c0938533053216f40b6869f8c920c640ef821c8533049c949853310a243cc2a190e3241619243388319256643c40ef86250e3e05c43c8825b0d3e0a62428c5050a061a24384825b02ba42f442880bd21614abe18c82968a7b43bc29f90e3064a14f42bc92ae8a7b140c872804d089a15dc87a8263a526098c033444da1de14fc871853d21e614cc28184fd009a0c94949838f0886019c1a591d90f66004401f882710820d64223848509820f541cd92830899097e906825ea557209c45b4883917a220c28946e58ada0c7c93c844f107e1b9445ac877116905be093816ea50f1eac0325239907e18a443b88a4a41b065486d4f7180ee02ca12fd0ed255a097a7b7c11f00963db62b7923880db173c307400180d600040364f6b83ca18a2455c3830b751d9618c829e84d70c74017833884bf097c13590d48d4b19c40f290f088bb173c3204337a1b61ec413388770fee48d2135c26b21b509b633885750c8109ae8728571009a4a7485e425fa1da097c872804d063e4a4c394806721ea098e3d98827108209b212fd0db21da15ec093826b241a4394026831f0a9217647b78f6b2526019c3d587b30f6222f44138877105a22ac42088072556096c0b881df2566482c8718339066e10c41cf84b508ba43d42b6825f04c648ec1ac839509be1124245887310d621fc4658823108a0ecc352874786320852352c1c7037e0a9222ec1df04b63dc47b6874721e61a94384870508ba0c4c3b283190b9e08540dd860e8d4b149c342860f0c1606ec3a08215050a1a923a3c689250e1c24362832b065211743a384a8a567192438552aba1ca013494980670f6221dc40d87b3104e21043d588bd105a483418f92ab08994a1e34487090e0a4a1c22e83130ec94aae9498549053608cc95290f3048242c2952c68925494836872920d21b54aa63388640a41b1c3c026929300ce1ecc3d887a9104e21dc45d88410fee4aac86a8571241a43d42bb92a925414aae026929300ce1ec443b880710361eac45e882d0e1e0c7c2a481270af64aac12d828d02e2077c10a821d0376192490590e3066e0e7c30785cf0cb243c2955d293063e1c6495590f484d743b4956826aa5631f343ec52af87060d8a911d22310594ab62bc8821864e0e241b1426ba1de439486d804d21da4a4c03387b3104e210418f90bd24f243d43d888771042096c135881b0f5622f441692ab8e1e1c7c18c90f3052e152c3448233254b1b2c2188443254948d608f857102b12086026929300ce1ec443b88070fee1ecc41388410f5622f43cb831f217a208486a811f0ae205641ac8157019a077c0f18009246a429a954c6890e3e43ca953c31917f94a9619c90e284d709ac86a804d2526019c3d88877100e)) (q (ReplayFast.packedGroup 6 0x22ba444c047259d206613388188f83012c3e048878ca2425a442c04b254521de02a92bc90eb0c94941487180b24a82437c31f24f1113602c844c90db04748e9474f8e7247da1dbc74f076d20a62a6920a81df036407740fb81b603ea080c0db02011d163988744826304740984135823a04d2078c0d901e103ce06c80f286670c741994335863a0cd219dc31d0675209e142916a8207036c08140ff81b603fa07ec0db01f9056e08f815a82a7047c0a94359863e0d620abc11f02ad055608f81548eaf1ccc3ab4355863e0d521adc31f06b51f8641487e08fab20a43ea47b3904e1eca41fc877107d212e453884a901b22e440647fb91861fea3cec8c30f39211e46188469013232c404480f9196203a435c8a3116506b645881ac90af22c442b47b7917a1eda1ccc8bb0731089645d82248f2722ec3c945cd912e17322b9c8890ae5144e443851290872214289448b90ea122a411c86f0915207e438848a901321ac24547fb90da122a1ccc84307310a9641182a48f3b207c1524225901208920d6c7fb035900263ce80088f371e6c00447938f26002292bc57100b2494e1f08356a46f15fc1af482d80a620b291ac059246909661938258a3f70494929442b8e7a10aa099c541026547ce02c9236a3e313a492b44ed81c613b28f1c73923c5476627291f0a3af06448fd51bf864a47623b1c57b23ad1a4e39e8692837304a40dc475f8e761d7a3a6c73b0ec505b6093816c82d7049c0b5439d86520e7207ac0e101e90536092814c829704940a54147824a051a0a4c12502910d1e1928346869b0c941a645d78e7e175a3a5c7390e991d2639c874a885f1ce43a44365864e0d92118c12b04610cae195842e828b04940a2410581c604123a8c7390ea10d261928348868b0c941a251b5861e47ca04ec73b0139464e02f9192a2db0c948da50b1899a45b2457c3c5069121fe012852302d9077627f862882b3159408f90b102b1075e0eb82ab03b921ce07b80b08f2f122c152887f10e50d86193844706c11446446888b117a22ec3cb88af00121444371429d832e0c64335829d237e167a8edc18123b5487e2bf91ac9157154c4555165861645923e9c7d3054a21fe43f88228ff3209c3fc50ed832e43b290ec181023e47540f2921ca1cb060487247c98d0e113c13787c8a3b7047c0f28657243d43d690d8598a1e720fc43b90f19126438e3358598a1b713ac8ed50d58afa173c2984867830a499a3e4c0d50dc64aac3e444558916219c22a50bd830a1c6c7b690b1a436166a41cc7991071429e3298596a0ab160c92f485b9186216a680c02f00d10ce618e8338912b047c0ac47b185c60b121b3c02b00d1097e08f928a80d70d9c237836704be498c82a90b1090600ac86d870f064e01ac0cc858b217a01243d8837b21c643cc1b285830b0e15fc87a827f21e209a432b86811a011ec6193806b033201a43d987b1104e21dc44a87f723aa429c878857f06c9429e035805f00ba435496790a686cf4154035836706d2097c931819921b6499422f90f5217a1c6c1348d03250a09fa932d05500d60d9c1bd90e306d2097c93181992162436c193806b217a43cc1b285830b0e43d413f871b04d2340a879c06b00be4a5c86a926721e50d9e82a926304be42c486d806b03324b3485e802b00d6066402480690f66209c44a836721ea1c6c9328d2086cf00ac0358199009201a419385832526435402f836690cf219c45c886ea4cb01ac0cc9264a52701ac2b287b110ee1fdc9659292a5a30e048d652cf8aca4a8a966c46d08be348438d90f4a59701748cb52c98a724a962af92998cae1662949d2a3214d4396335859c84bf097c87252898a6e1c7492a425fa0aa01ac1ba85630332097c3d98827112a436c949928884bf013403583750332097a949c66b00d54a2603587230b39465602f9194a4fb1d547355271a2ee4952932c06b0ac21c5c93e41cb8f66072c2cc526380d6162c0d4521983961eca876c6610b312266914806286c71ec410c8877100d0d2e2bc832706c5028e02a926480d70d2c86a90db21da415444c806b21ea012c39580a321e50d8e1b4836291330d2c86a90db20aa012c87688990a9643cc03590f501471f04858406b80d643b40518579064e0da492f489981460d2c876857900d60da40cf85c09033060c025856f0e2a4b221a5d0ed014615e4193806b06d2017c1b14171832a4a62051d055014605c4005801b21ca01ac1b490ed06de438c2a6847b0695028e05190548f83090438a91f88a1b22f444c40a3a1b643940b880450f82016c85e850d014643d20b8c1710e1e4394876872b20aa43cc86d804d252642c41208818a3f3060c877c26723f23db240cc319032a0a7c40c88a30f5e018a3ddc8bb0f75228645888a0a12f072429f83ab2571207602680bd103924463f7821891e702e40ef8218903b09bc227926324691f1608f921882e3415487281710f83435486d805900d60da4876836f033e438c2a685c10aee43d428690bc82e305c4026905482e3436c85e87c5217a05c482a80a3a14e43b42bd812721b60c7c035836906de4a4c0ca90e300c60c942a6920b0f5622f43cb87b70f82028c1a591d9007e0e7c8589097017a01c49388089010e24440e480c321de23cc2f8928304a91f1e465881d054905c686d90bd02e21f1687a90550a1b) (ReplayFast.packedGroup 6 0x12a205dc507229e4c6484780bb06d20df41ba837b229a451c89c803f078a4d148b683470a66155c87b843122a600b485d90d1048602f406381348177423c97e8507229e02ec87b853b07d645442af9319211e01a41408893253102ee1f59319211e02ec857804700d202ec85783e7228e4544283914f0abe4c643d48281113e224c32b92630b3244e427f853325ce4d141f2914c817700f409283eb07ce451c1938507229e4c64847807700ba009405d924101ee4d3403487a90c864afc8dc844701a643429a6d2fd211d46e602e908f0166465c0ef858723714d2e0f583d8a693224c9a3c28100014d161bf8896a42b49d42cc51b987b2442a439c539264d0fae30c908e87cf423c30c83e7227221cc1f5914c90e7423c02691510a0e453c2af931907be48521f5c38b09f60f1420e43e7a2a2141c8a7855f263214e41f39183111a4a621f3c507229e14e4847804d00fe45442af9319205a40c403487a9240a0d5c1ac83e707d60f7c993470b8a9a0e3444b45078a0e4c648a8908f206640bc8dc9147009a21cc980836f214644e401490bb26661eac3d491b30c86097c885805b0e1643dc0e18131047a4492999d08f214600a40314873a2a246e48a38569211e013498c887322721534999910b03ca45ac0ab914d0fee0e34140889700ce00a4851533390e644e48a891b9228e15a4847804d0a0e4c64819902f00b61c2c87b9345005a4ccc8a6470b80821c2a9a2c54d071a225c851908f21ee00b403387ab2366070c0989341a24a4ce611e90ba912f00fc44b4873a2a246e48a38569211e01342839319205a40c4017923b00ce0f9c1f583df0f561ea48c191b30c86481495f825f06b2442c43990f70a8e4c44993c339240e12d4991c4250766212c40f487380b615ec847804d206640bc385819d001a05bc85d825b21a202f443951b9a11e46e497ec04921a146e6283805d0696454498c908f217600ac03187a90c86097c88587ab2366141c992914d00ba40cc81791b922724c9c85192fd21ee00f438552fd8a8e4c3c89251b980ba46e23f4d0f70e17067497e425f8ad6097a283d0af0a0e4492316c0d5088e465a283d08f0a0e186601590ba8a0f1fa4851908f22a207a4023931926861ea4902889f0c5a451c9a086190cb2141a316d301105918ae11f93388c33454498c81e9211e011c9a187a90f5a201438583890c86186495593232215141e31585070c594d068a883e526820e1c8a647e9a11e45440f48047263200a403893430f521eec05483e507de4d043f4914ca687018c8475341a11e011c98c915107de451c3f6805f00c6442c3d4856b0c86221299fc28100c54cf61cf933b8a8e481a992c57926494ce62a28134a517151c94553378ad24cd6014933387be48ea1cdc39b0bad4cc6113827ca383470414d47e9870e451a063c7e9018d4c06847930106de00fc89c532f89f6108a996c643261a4342995c54d22714ca6033922902ad4c9e847931d255a451a439c87301a14c961c38258a647017c3f6532187060d2298fc58702d94c762b4804d00520f7c98dd31506ad4c06847836906e60dbc9805317808e4c5a98cd125032a423a98bc82d262b20dc03253138cda0dc42cc53118066070c900530f807208f409a530d80aa099444a530b8ab2052a910d2210b394c2628a91aca60f153c0a45305a36622342cc521d87c24872981c8350f3e04d2980d14d2272153444b52ff8cda453297ec57b0a9e05bc0b6814b22ca052297dc55b02954be63dc879aa5ef156c0a4518b873e107a3f4d18b0fd14bd6391859aa437159490d52f386d20e041c29139229a195493143d98aca061c0ab43d387a612441ec516b8ae201640f283df22d50a662b880590c860a640ab52718a7249c48fc52f183ee16048cd515783ee455a93bd27723f14bbe05e80d0a5db1aa429852c586060c6a941c035074e104c42a885323064814941489180a620b40f492c490d7089c12746e38dc621ac44852eb845e10aa974c1b70a61485e90b8356a5cf07a431452e583d22ec2971c07903714b868bb8594a5bf05f4226518f8a7e01c401a81c90112463c90352dd8aea152433885bca5b70e948fe52d9861e0b1296bc4c3085d467e08c8b7480a301448cf521ba4ca19b490d52d589820f3a969c5cf10e9485e90b8412a59f14dc390859aa3f300d48fc52cd8e461672965c54306714af68bb8332a557078c0ab4dd5848210dc6ea52a38aee1c946ec52a197ce033c61f529d979230ac1498bf2a5270604869459f89fa481a2cec59f09fa167241cc83906ad425e38d9096a52313bc0824f699eca3da4254528b874e481a941d20709fa0d5a93cc72b088949de8bb9262a437486c931526ba4c614e401c888d23060ce2933c56306ad499602881e30aca055a931c5390b31497e2bf8364a43b158c3368357242e1052909d2912469482e18c87c4a3f30e9c8fe516ba2d647ca8fbc5370e42167a8edc5530691474e2d787290e561a4c298519fa4ae15c40f1916b90821fe40ab50d782fa435a8abc58102d943b62c38364a1cb15e41b240a181421e6285ec56f24250a76391829ca12f159493548cb86ea49da461c183253922f62b291da917714d487648b98aca487245ac56521c922ce2b290bc9163012c8fc46e580ae1b92457c0571169229e093919e91471cfc8ab4897864a))) (q (q (ReplayFast.packedGroup 6 0x16c978406fa11e453c1ba90af0f5248142b190d10c860d641ab92bf0f560c7c98c81450176185c91a910b00b601bc97790ba80df077c04f80f723b2032c17e80b90fba01bc3ff8799024207b2857d31900d2423a7b8c02d244a08723fad3470fd50ee61dc908f01760514412910b00964c643fa90f7005a019c3d591b3215e11647b890a3262208742a3914f070644e27b8d157028a42bc02e8f70a39b159429d866d0b31455e1dc908f01760514412910b00964c643fa90f7005a019c3d48643215e11640ef83d90712453a857c3b9211e1fd487b802d01760514412910b00964c648579294a1e30c54277874ca15f451c05d8145104a442c2b89319265a4492421c4e90e990ee60a280bb211e0da422c914706ea0ee48a7445980ba487a1dcc0bb0aea423c1b983b908b11fd605d908f0fea210c1b4921f228e0dd41b9914f229a15d42a790338cea16fa421c7f50176210c8a3857f243e40c62369196a05b10dc96547f5828a01748a3908f0fea453c1ba8842872f460c025811f005e14e43cc8339240e0e5c25a83f5103f1e8c40f48cb8ab60e2c44b484381760514412910b0ae24344847804b118644923fac0bb028a2094885805d228e15c4868800b211e012c98c85750a9e052c1199125089a09943fa91bd05361c3c2e083691185209602d91568fd301c40a987e5814e1f0e06487988ecb1ea432188888b9b14843e14573807a0522050c7a9257e190c3d5811f261a099405e850b02a602849774131847a04c20a2d0bb211e44940a2910b030600ac857804700c61ea432181e302a6099486840d38ab6034a1dcc67522990a760c585450486018c3f28134828b0a748a78145215e02ec2c08573227244941dc90f7071e1d8a1dcd339077115ce14e914f028a423c85780470ae6454c892908f005e02ec0ca93430f5646cc31590f70a9e1d8c0ce8483241115ce14e914f028a42bc05d8581224a15cc0ce90f70772051414e914f0ae606749a090f68ae702ec2c0854b2412120c2df43e7833a052a1e2c72b0b750ee68478195005a011c03187ab236618ac8a9854b0f5e46f43d49205026a04c427e8547038644e4851870b229a0ee42dd870f0ec90ee6847804706d20e0c9299146853b02ec2c0829d228e017c8e6919687472194228429da11e066485783750ac60f9c89c83b9005a00a487b90a3053a44941e292ff07450ee62b1908f06ea0664857923b07c245341c585730a6614ec29b90f70772454a2b9d08f06ea158c85780470332019c14090f087cf158c8478375033242bc0238235805e079e0338281112607063359262828b423c85780470c9205140b981c103ce08d48a391250747423c023915121ee01042ad856306ea0a741cf83a3258e0e2c8a683e1242d0e8e847844322a642ec29b87210056232a14ed08f22da0e2c8a690bb07c200ac91d423583ce02ec2c0805f25a1087629d931083e3156c020834c83cf05cc32480bb0b02423c89c837b005e019c140889324c6158c8a3805f0b16472434141c182e61924847814f008e02ec30b902d2062453c2db86750b5a16d40ce914d21ee449408e802d06324d0c3d587a90f5a0a048c191b3240a201442b862b043e08748a981bd038607040f390a303e244e418e83790a8e0ce409a9207086208cc11a83a307421b2c41286850b9a210c2b983e106aa105426b8425091507c601f83e6828b192485780bb03e2453c33a914d028a44920fac1c316d9051684780bb0b02011c0ca831903ea002c02f914706e600043d687af100a46f410e821f03be06ec0b5825b052e08cc0a2933921ed07d6847819501761604819902f02da077c10e880705024d0c013802d0fd107c6324908f017616040238199224a4a640b681df03e243dc016853b22a2451c8d6836900ce1eac3d68281236620144498135043a0a4c2ce41f1817616040b7825b211e07c4020913906f614e414e41f1817616040b681f502de07c4952c2a904f94a66324908f00be451c1ba80010502224c96641f18c9202ec819902f03be07d40f882c5211e066405d8581254a451c02f9181235a089c1b4814525320002952c19906ea158c00087ad0502201444982190b3206ec2998148a53306ec1b151b9900a08628a8c56306ea00b4283c53b2429116e2ea81b888b3423c1b4836f265616fa063c5270a2e1b2a05dc0bb018e4c649a4908e888314ec2af8657260a4c4205dd1512632031c283914f017643dc29d92a4878300a4023806681774544283914f0ca611041408893018e02ec85191510a0e453c2af9319211e498c2cc83c1227214cc29b914d0082454c99a8443228e4bcc9634441818e4c64000908e87cf110c96343c1818e4544283914f0abe4c642cc92630a6614dc89c915307160ee622180d380824b1a063c507229e434406390f70a760f9a063d08f21a2012405d90a306d2141c8a7837d229a0dd48a3837b227200a498c9033205e45b41dc83c1018e018c8d787a90c86034a1f3c0bb2146423c01493190092018c8478507229e0dec89c8375228e0df48a683690176428c0149319206640bc3d587a92366190c09a80d307ce110406383b9235a145428f8349001a0e72220c3c108820d142ab90bb0486454a069c507229e4544847805f00ba034a1f3d08f0a0e453c1ba914706d246ba069d10b269642ba063c45b08b2) (ReplayFast.packedGroup 6 0x33329aac1e9043102be0578ef49af327ec7bb8ead1af2062c5b64d83875633526bccee5004e05cc09987eb05023ab46aec173094e127424a84a301ce038c0a2888781723c423f7c2ad057e076425380e5092a039c8dd83d70fde3f5c77283ab03922e523f7c495094e039c07291bb07ae079c01382ad057e076432887ef110e3b4473f853f1aba3b1c0b6855d0af63b740cc93549abb05fc9b0488781ce038c0e48887075635746bc80b9138535e66ae849d056a05b42c287671b0618946bc488783923a644438f8102da15ec7e7819916d9221e0f2817f19991fbe32880e701ca46ec0138173027a4d8c0e488871d324d947c081e50ad6012c10c87ef02ad4d960b980e701ca46ec0ce8fa31f9e157c9b29367a69222ea9b2c2b505760da41ba8fc5232643b444ec45f04f9221e0e480e1075614fc4438d5d18ce358444e81e51066481c19d80c31e323a1c0ce837b1e514d8e0b9865101ce03948dd80271da239fc29f93611d8e067476e855f26a94d8607380e303ca15ac02581570fee0a0405c935b828a3ae29abc1e901723ae24fdc9fb26ae3b824fdc1c303923dd24e1c9c303d2078c7cb49c3894e127424a84a31dee079478849af81ce038c05c495381ca039c4d741e7a6b60ab415f81d903ce03940738953038a07247628125138600924e2c3e1269d270e0e480e701ca071476291bb092a129c1eb8ec7057e0ad48ba81f91d72270c0f185e713f5270e76382bf055a0ad424a81f91d72078c8c28a14937f48a403349af8292049428d802492a70ab415f81d903ce4d6c9b08495094e0f5c8ba895292ab25541d483a51da1255676b83ab1f95254e15f80e5056a039c07181f9135e255401289c312a64d8c4df495581c627144e0895526c7029477e83ab1d714d8615682bf03b20394073832511ca00920bad36102ea062c74853619ebe05fc747535f8c824d768ba81f8a6b703940738ee126b600940928f7503860ab415f81d911c94d6e15682bf03b2079c7c98ee101ce038c19283271fa63fbc01a857100b24d747ba81c30a8e05d4900935b0fc54d767c983271fde01642b883251fa600d428d80e701c605240b98ea906de019c3d4935b8c864aac9acc157253e3c2a0f3c0e501ce049c0128325064e146c9ac8ee11fa63fbc01a935b1eea05240b9819d1d5240541bd804d0ac6079a9adc1c311d14d669ac81c511d14d6628d8327064a4d640e488e8a6b33b447698ec50a7e05240b9819d1cfe3b74017837b009a198490ac563242926be07280e7135e26ac0125357838a3b129aac0e701ca46ec76880271cfe0dec2cc889326a70a049a8c0e701c605140588eb8a69f45d475c474f89920b8c3a7534d810603c29a5c15d034d4d0e2f885fb0a614cce1ff84af010603c46429332a6830ba42689295230a1aa499653398e7e174e2e984a8a66b0c9419483cea66712bc1d9532d8bf217bc29846b18d621b04298532b8a42145436553198bfe0f5a982c557258e023407a512fa25e420c1b7913a80db19cc036530186d60de483252ff89961ad494ac2e90e9512262689294874312241d0843aa5fb0c4c100c6ef09d61d320fec201056607f2979c63725e30c4c8d052ef8ab20522973c2dd2309456e27383010dbe456a463c555029112ee1698d850d421f5446384ba8d1f1a3c1954245837a09128adc0cf0eae456c08152d18aaa051a966c6f10e994b2e2ac85550ea14a662f791e08977179c25d8744a52b0ba48c242a3854606f4123525d8c6e1b3a929c5b503510ece1ca83b2a42f1adc3a5520982ce49328abc6fb0dfe454e2fe85f30a614496173912487eb1e8c1fa514d89320f528a3c553258d44e640987daa24b130c85f510b8b0205aa430c7d510c143de0a88272a1a30e541fa50bf8c02461285dd1a507e942be2c1835ea1470ae40ea508f90ba10e2822c30503fd08e611c87c69baf088c3e34d85859a12d404180f3818603ca642c84b0fa120de2a781468fff3614721808319090fae69a80a519d10ee61dc83eb00b2015c82243eb8772416c02a904887730124025804d217d0a7e034883706b10a662a39310852f062498841ed8c5608fc8e04145808e018a05dc7f5261d01be85d912500de0a7c09683eb017605149a683b92632423c11e80690f5e46f418c829704b607b40cf406f8176051414c8459228e01bc8478373229a19d4997429f8176051414c8459228e4d3403785752632423c89290bb0ffe4c041b783732272453433a933324ba1ebc387872b237a454c18c8241053d1ffe03783b921ee449405d8145053211648a3819d22160fac9a693190ffe42ba14cc06f071e0a623d8c57102ad186636586c5044e1ec214cd08f227200bc0a28619228e0a6402d910b21a2455c3d4864325be449214cd1390c32451c847802f06d24d3498c81451bae43dc2a3914f214601dc8ab87a92632051414c80baa2af0da49a690aea29f48949884299853202cc0fb910a9baf44e430c9147211e00bc03783b906d24d3498c819d215e442c89287ff8f5215c49964619871201be84792fd00de451c05d857f028a01748cb846d08b111369a4859c80df423c30c908f229e0dd40a280bb215e1ea432192bf21a201bc1ec910b03ee07b412d81452176375c977406fa11e453c1ba90af0f5243443219319028a02ec037825b03da442c226912483db)) (q (ReplayFast.packedGroup 6 0x2bc15682bf03b2079c14b8fd3004e3b84131901506f6066429c8f0b07821eac3d482812306190c44991f924ca40147c990e30ac2158c8178fef08be0e1487642639fa60d2c131836906de1fb47f7434b832a3ed2131cfd306963dd42a78f2d07321eac3d487af2306190c8de902d20520f141318fef0a823e4c0ce857b028e05bc1198fb50b97096c9574567a56616f22a0c0e701c615c4442935884c7153c2bc872b0712098c2e0806f033a3e4c7b68fb4878b01247a9434b83160a643f58281078a40541a58fef009a0dbc03343c583160a643f5828106f60f0403384411e16012c81289af03ee3e4a1a5c18b05321fac419828106960f049458f0b264a401214bc027008227ec7ba8ea91e5a062c14b83999ea60cee0248062852f062c3d591b302623ed2099c071011102be15682bf03b204cc73f81c9094e125405783d51af23a82057c133055a0afc0ec81e7015e39c473f81c9004e129c06b80e1092a038c1fd8297065a0c7429f83ab07ae26f46338c9d09f645d46be8e8309ba12cc27a8071231e21e404483690f6a1ee490f882f1d3a0cec2a08793084e20242e583e907310a5e0f380af026639fc01386231d32047414b838b243e3a7418f854122ea3a0c03883c48a83015c745418983123a5214bc541052e3a521e2ce870fc61e4c05e8e8a82eb152c1e24133815e079c01381330ace3b4c4108edd0a6a06646b3817526a61faa6b3c199004e039407391bb23963b441bd8ed725b6255641a87b30001208605781330ace3b4c2bf88208acf04cc05781e7004e0ab415f81d9092a45d475c81cb1dba15d46b2856706de0dcc7688ed7008219d441489fb0e561d446bf8ee88acf009c0e58edd009a019c3d587a9230646cc32189550ace0674763857125552556762854102e9159e01380e501ce46ec7688ebd0a7e481c81689550ace3ba26b2c1951d9505d64fd92011d8904ce05781e7004e05d46b28d670266072c6c0d1751e0d072e02686610a6a06641ba92148267013401381cb1b023f3c0208f73031604cc8d8d33f0fd536061b7918e8397198429a819906ea158c0e583c09acf009c8e581c91fd219840cc8d670f56200c10c81df135e05147804d678a6a129c072849d092a128c0739183236604cc7b491bb1f8a0eac1bd92069acb05d40e481e7004e359c1d4895520020104330819900d608743f387eb100a0a0410c81df135e05147814d6386d20df422c8fe882eb02bc0f3802702ea15040c593110fd60a046b18d810316150498887eb05021f9c3dc81c9004e46c41b48063000a011c04483a91ac946c60c5854126221fac14087e70f7207248a783c1000a02241d489551e063f941c184589ac705d405781e72362358a6c4cf0126ae3e126b1c6750316150498887eb0502009c6b18d81809a018a6bfc6650e8636226b1c2ad03920afc0ec82b50636358c7d34d6b811200140314d6783920ab415f81d9094e12541ea8b949acb3c0c22c8fe49ac7199418c8d6a82eb02bc2ba81c903ce009c15682bf03b2129c072849501ce359c0ba8173033e46ec2a7813d07ae358c6b283ab12aa3e8c7c086750096018c3d486431eda3f7c3928d7b872216ea6b2c2ad092a46146b24d6981c2319c06184791af535960708c671ac236046b280c31af611d43958d7d0efe35fa6b2cd61056a0aec78d872b1afe1b1c144868904f635a26b1c495094e0f5c15680e109461d442228d631ac2319c6c08d7b0d42030c79a4d63875625547d18fdb1e3e19d41208d630bc235928c5d2071b07488c03341759ace072405782ad057e076425384951b0605d43328cd90cea0f5403583a919a9360e15682bf03b2129c072849501ce46ec1eb918b03923df47d1817f1b05462e0e482ad056a065418d831919a1359e0e482ad057e07646b3819516da02bc0ce918b26b7039c071935783ee02e28c5cd67015e07240f380271dea4d5c038867526b61eac3db808907563d8c1c6918aa6b7065401381449acf359c0ce8f609acf02bc2ba81e7055a0afc0ec80e501ce20940b68f612376359c318876306d23be47d1918f8756463a9abc2ad057e0764253849507aa01ac6bcc3a91729359e41285750026039415682bb01ce46ec2a78837245a3be47d1825307561ab48c783690b81228e05881fe8fdf46cc40146239d32010474740af857e0ad405785eba2ea07fa2b3c39124e502be3f785670bd63a3c15682bf03b2079c6bc865113f6039c07186230f5a20149aa80ae8c47009c03180491e7917ae747817302ea06640b6857b1ee5159e3f7856702e605d40c5818d02da15ec75245678ace0ab415f81d903ce1fbc6bc85c913f619442a081330fce226c40285eb043e27ec15682bf03b2127415a91a10ede2e922b3c2ad057e07640f387ef1af227ec24a849d094e128c45180271d8a39fc2a0818b24021f8c32193570ace3b1c025825e8acf17243288ec50a82009c0c592010fce226c2f691b3111a1fac14087e3257e04740088013055a0aec9b08edd0af6466c76585671da2255418e86230f2a1a14298854b0b5a3ba4128823f1ac5188e2b48ed3264a4d6a2b3cecb1d8a04740088013055a0aec2a68ebd049e14c411e86851366356c3ca85670c463bb437d8d66a6c3157c2cc836906ea3b4c87691931d7a3b0c223825b00924ada9abc2ad057e076407380e326ae) (q (ReplayFast.packedGroup 6 0x32723dcc369243e14441bd837522a1144674e836d1d310876057804f0b9e11041b482bf01ca0ab415d84a301ce1fbc19285532376074c2888e7f1d1e3a840e18033031a08741b887e71d3a1ee42bf845924be3a0c22f813311ca0e7c29883450c261abc349451181ce039422087ef2376013c1b4819906fa0dd476b927b00d63f9410e84590fd63c0c1408144809f110407280e7009e14448dd87ef8fde0dec1be8fca8fdf3a841bb8e988a23013c22083690a2239fc7568e8f1d42195c2af81c30a76063410e83710fce46cc74e8805111a08642cb81e51d2243b422f87171d6914460cc837d1dae49ec035821d0fd60a0419d8f4c809f11041b480af057e0ab402781d30a220dec1ba87ef1d8a3b44769802d0aa60f0c1a291ab1d7a110c75c8ee9008e0a723f7c199057e0ab415a82bb0052285c8d581ff0fde3ddc7eb81c3043a154c1e183450fd63cc42218281206a095c6ae89a98486333a3f7d1ab033226a432b8f630fde3bf24d4c6572356066415682bb0aa60f0c1a2844304ae26a478b8ef10fdf070c10e87ef26a926a615f82b5235607fc01481990b1603844d481c31dea01c402381e913ea020c6c589ad255527d66338c5e935b020c05f89f513f21e624d4c6570052066450d87b72366359c77a8071008e07a404289a9135a356c05f8798943700a43d5880306764d547794a1780520664253849d092a128c7b4821d0fd60a0419d8f488a23013c2208369015e39fc7568e8f0cae157c0e1853b031a08743f391b3100a22349aa85971d0646ac74e836d1d32154c1e1834508861c74758404f88820da415f80e5056a039c8dd8a171cfe3ab474c86570abe0db474e91ab1d0607fc027817303024c7c748404f81ce03941938e8700e246ec74c80350a720c7482a91af235a3ad474584470b0e1c5c02780bd1d22165c1378510942f039c07291bb06d20afc24e82b503320dec1ba8ed11fae3f140148f1f235607fc77e8071008e07a48d0832720aa3f7c7a28755067602f450d8a1723bd46ae15f82b501ce038c05c91ab04b14aae3d58062a42b4b244168efc888345a42205151a3963f126bdced1193b154c64e4c67a33a068a3fac443068911062208199015e1fd476b866d22a24854762853b005a4d4414088930b3215742b08d7b18cd1fd622087f5255619ac99f52ab894e125407380e50fea46ec1e880af0aaa049422092ab03320c9c01292af0b9e183c09c866b17054ace0ef89aea55f11043fa92af0cda039c0728125064e0094253849523760f449558199015e4acc7eb93490abe47542cc870f0a6e3f6c5c18555027a04e430785270a3e1b2c23c846706c94abe07380e5237640247e5865725651fd622087f500d619b422092af26c24aac0cc80010f56460c8fc8f630702302a957c0290332158c026923b1ee24d92955c441033202bc3249169255600a4957933f26c2158c6be923b26cb01ac1f09363a2ea3bd29b0c199094e127424a84a31ed23dc49acc0491e914d5e7e28d7d1ec54cfe014819901ca039c8dd933f1f8a3f2c2b1923b26a70f848ba8efca67f00a499f8fe50ac60134812533f92aa47e2957c0af088245a4955858b255e1a02959c19926924b24931855d0ac235ec81c52af8c921fd419380290332039407385cf0afe00043d582812306224c2ce92b3024a15548dd92af0a624ad48fc9263205a1584806868920214ad638b871d1fbe1a247ed52b380d61c5c8fc8c671ec6117c1c08364a55f039407391bb1e4a47e478f47f583321fd410e52ab8c92066476b9151064e4854762853b005a4d443d58281230646cc4498135239a3b1c09392ab0b323b442af856107023b94633845f24bd4aae32481990b3a1c3c1198ec5005a14ec156849506724b2493184310d3a3b942ae85611dd2173c6339255a3c2185290ac19922a20c9c07280e7024a15548dd80251da2009c75e93510f560a048c18893205a4b249318ee91dca15842b285cf1dda3b1c344922ca2a303940738ed31afe158c02691bb1da200bc812d27524c535fe7628ed31afb01348a84441a2d211046bf858b0d0111068128d7f1d5a195c2208e991cfe48546be8ea0a42b0e148ba8ead057e0ad474181ff03d236a2812cd7f0882162c8129169855a038415a80e3205f13ec814c31b0235409674e8ead1d3239fc25384951d420f441c983a707be38b27bac07111230fbc4484d7f815e173c73f84411d3200d429c82bf055a12543358d7d1d42472c3398e9d0ac635fc931888d1116460c8d986430672481c6b38431073e3a3c09285550c1e182c3a58f750e4e15f48f086890d9645a44cd4f758ac6127415a874d0c7a02dc2c081df1d2201640ab4e318e9a18f26bec66b23f2460c4468d7d24c635fe0cb8e949afb15742b085631d6a3a746bdc45f232d359e0c6821c888339fc07280e723763a3c0c6821d088246cc756888d1ace1c8c74a4d79867e00926b3c0e701ca46ec747818d0a76167492a866d1d3a3a841bf921e993b0f0c0364c6783323bb47bd8f710882012c02390391f3e4d6c78a49fb93f616042be8f9e93f740e42c28f96937b01341ac48218b9e48b21a4c5530691188e2a9838b06930f0c1a4454184ce290a1e2c1750e950e6635a874a8697039407392b4852f1d5471842638a9219dc6bd41e78ce2173c2dd91d30b7d02be0578ea922ea) (ReplayFast.packedGroup 6 0x31fc6b68a89004a05047948dd3018601949118334811701d402683730052062c03387ab0f6e04cc6c04075809a0dcc01480e501ce038c1d38fcf23763dcc0c581c300ce453c3d684fd100a48ec1f0840111e63c1a039c04f03ea4ab475280731dba039c07291bb1ee6070c0c58327024e009479480271e9e0cec3d591b302623ec2039c04f08824ab480083432032196c7528e771dba039c072832703ea049c01280270b0e035c7e78379074e3ca403981c7037e3d3c024807500ca1eac3d6918310ae0cd42098fb1086a10cc1f183dd04c209743cb4075809202f403287a9257e18b2039c04f03ea4ab476e8ea5088240041a190190cb63f3c1bc83a701ce03941938127004a009c2a08f7300ea3ca4253849507a239dc06b8d6d1ad2358409e807280eb039c0728327024e00947948e77004e035c0dd813900e74c7c8c081df04b63d3c02480bd00ca1eac3d487ad23061edc95f8805240e0cd4044808b01aa034410d85010a0a10d421980c300ea01cc07584e305e608943cb43438882013c9568ea520023b7407380e5064e07d40938025004e161c05784a7092a0d0c1e88fcf074e15047b98e091ace2de2704c5cf0aaa48b409382ad056a125409c86131f620c6c8f0874b0632408435487191c1115061bc854113590d0e05785cf009e4ab476e80e701ca0c9c0fa8127004a161c15f82ad092a154c8dd922d03a63dcc08e81c30686184c8f083270576128c34991eb07020d121a1cf291d4a3b7401380e1073e0cfc1a184591e0e2e6459788e7008e01c409980c125f145ee354869299bf201418c821e98cf06547be4a1580ce48a412f4a079f160de47c048858096226412f47f5a0120de47eb41f5a55a07d22f5c6a90e9515068bd928a83eb110402782bf01ca0ab40738edd1d4a40047c7817f0a823f3c8dd81d31ee6068c0fa4541809605fc01483a706f2019c3d587a92306190c90384fd110a055c9598f06888317ac02785411d4a3b742209019057e039415682b501ce0e148d581ff1e0e07a43fa8a072376074c7b981c318ce3332503c04f0a823a942f582bf08820ad41c291ab03fe1fd476e8f0720323ca47e78a07233a3e3a503c31d00e2011c014811f04be1fc43cc80bd1e9d1fd60b9817f263e3e3a2f5c04f0a82110415f82b51fd217ac02785411d4a110480c8edd01ce038c3fa8fcf06de28523facedd015e0394073855323760f0c3fa8a06942b3dd405c8f068feb0e2c3fa4a079e523dcc0268029053a40722a0c441015e0afc15682b50a9219dc8ef81d3140e3ab450a8cdf033a150266fc3910b7d285675682bf056a15ec2a0ce9103f61502503c2ad057e477c0e980af0cee152422082b522ea07fc50a8391140e1d8c2df89c30af233840bf8cdb9d8e3e5c7c28f751ded28562209175055a0afc8ef81d3015e19dc1b4876313860ad40ff80e701ca46ec2a482bb140e16fc2bc8577069609ec0a0831b142a065466f8cdb050a337250acfa706de3e8a503c0af0cee0ab415f91df03a611048ba876313860ad40ff812501ca039c09c834b004a0f1450a831b09f627b43c38a06a4f707ec4d7522b805200bc76851df888202bc33b82bf056a45d40ff91df22a345449158b9104122fea915c207041e2e7a8a8cb8b22a22ee28efc2b5055a0c6a8e9c789177545461098baaa06b3fdc81a882d1e2538c67bb8f651b1715a491d4d5d9ab63b2c7d38fa31ec201342a3914e9ab7062c667c1951ec127e60be8e948a83079474a82ad056a0c6c32c83191b3d11062a08441015e173c33985490c1a15d44fc8369078b0ab424a83c4943700b40148ec493f30e4405785cf0ce6152430689f9024e15d415684950b761d2c30682ad056a1aa418d85311376298c1098a90935b062c14c4441815e150464e804f1dba3a947e780291ace11047b982990a8e1fac1408953229e0f040258f0726b63e3a4a9c36906de487c7f444419d4a359c33985cf0aaa11044a9855d0afe16049158f8f00ce1ea48ba8a1a92a7173c33985550c1a254c4d68ccf008e4d6c7834ccf8aaa01b41cf85cf0ce6359c64e8fcf093a0ad403387ab0f52460c902920709fa150c80e91cb1fd226f4223863d0c821d340ae8689199e1c2250dc643110a3c1a4a9c125055a12544a9814700262076358874a8a8302bc33985cf009e0afc15681bb03a61554220854114363b748e58fe91ab615f42c090211f1e3ca40bf881d1e9d356e8e58fe91ace35746ad4d67832a3ec26adc04d0052019c6ad87ad03be201410a4d5d86323ec26adc67308b9333e15684950e4e40743a58fb10a86182c0ca839f2315286e057857514361ca41314a1b943602ba62fc5750c79286e24e85750ce6173c15a8e3093f315d44d6c2bf056a4d7a3f3c6e70c79150602780af0b9e19cc15682bf03a615542208ea50aea155409286730b9e0ad415d84a304c60e4439485bf0ec63ad474a827b23a61504748444181ce03948dd8125055a0ad415d84a306d2487c2208ea50aea16fc2dd87630e52474c7488e9504f60c6c10e8eb488830da409282ad056a0aec251844106de3fa42ba85bf0b761d8c39491d31f0a3e9c13d831b043a3fea220c369024a0ab415a82bb09463f3c2ba85bf0b761d8c39491d31f023e8c13d831b1fbe087613383191481013e05782bf01ca0ab40738441009e08743dc91bb03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c0e18f688173173c136407587c23bd2039cb2d16f2020c5b64065857e0ad493d404f857e0ad407380e3088201cc0328fe50316402402781fb1f1602e40f28f0307de2ec2027c44100ca3a840398fe5009a086c76b81dd009e01ac0e18fad1e4a46c4098404f8882013c039807500ca3a847f2821b03ba15ec02680af0a92039407391bb033a3f2c0b6816f06de077c03387ad100a3eb411287290acd089615a82bb04f907760ca8fac831702bc2e7804f088201cc03a86710aea190415f82b526ba02bc027844100e601d415f82ad03ba062c0e941dd8ce2173c2a4883d0c1a0894901418b8ce206743b1848325b904ce0bf8571247501960ee821b00ca01cc099818b04c20e9c4e28ed284c34d4c7e2418b80ca077410d813308020ff4220839f009e01cc03a80af094e0afc07282ad093a125425180e72376074c41e8261067e3da47f9818b03860f8c9a38806867f129c24e84950946039c071804d07be0f847bb8f110316070c05c806703be0d8a130c2611da5086e07280e7143646ec915413383ba01cc0998ed306e61104032839f015e013c03a8549055a125410d855d0ad215c42b68ee51d8e3bb42e78671024e182c48791e08437013498d4133809e1104039807500ca0e9c099866f03ba3f141b980af185219c410d413383ba00a42208065073e013c0398075015e0afc07282ad01c2039c8dd81d3107a04cc3ff865b08163ddc7f9818b009a48ec27e914e82670e7c41e80e701ca46ec2a484a7093a125425181331ed23fcc0c581c307c6335c40185b723660d149888443086504ce07380e523760dcc19f81c302650cfe1c78d6e83bb01941cf804f088201cc03a80af057e039415680e71cfe3a741d38e992376074c747883d038610d2032c0af009e11040398075094e039424a80e700ca39fc19f8e8f23760f4474c834303b900161b5803508264a0c42a80050f6e02221a1c83d0aea19c42e781251d3a0394073864106860f8474181f71d2219bc5558025027227e469543438ce219bc72141dd9d3a0dac01a80e701c63ab432d83df0ad23dd41a18e8310aa214c05c9183113e077c0ee9206867f019415682bf025a074c73f81c300e63a7419f84359d5a0f7c5cb433f855a0afc09681d31cfe070c057804f088201cc03a854901ca039c2e786710aea20f43069203044a0c94280833f086a0092280c19f0b7d022e2a4850080cb02bc027844100e601d42a484a7057e0394156849d092a128c073806506d20dcc1bc8ed31f8a46ec0e98f690316070c04583e31fe614062e786710aea0f1430643e381ce038c32d935504324a7c780408b8052200c40387b7050235aa032c441009e01cc03a80651da63594045426187be3b92045c04d01ca039c0458ec5237648ac76880670f56460c90384fd138a48ea045c04d015e152415f82ad025a00b40e980670f561ea43d69183240a215c99d8ed106863b942e78671107a18341128ec724ae4d3a032c04f088201cc03a80af094e0afc15684950052022c096818b0a82074c03283d11f8a20f499b8fd680cb1104032808b03160ab415f812d03a609845ca8325055a0afc09681d30882013c039807501ca039c1f18025137216dc21ac66f139d10ce2a28ff687c70ab415f812d03a60cfc5c9426181ca039c4c18cd5130a334c6bc920281171104027807300ea02bc25382bf055a127424a84a30116074c7b48133999e01340148549266e019c7bb87a90b9e19c441e920504c1022e0328029088202bc027807300ea129c072849501ce46ec1e8808b086605cc0ce8f851f4e012c03387ab0f521eb43db8643100a04cc12f83e28867039c072812501c2034466a8d1518c6264401281411e4633c406184791a4d03460ca8fa6811700a40269315009a129c220849501ce03948dd83d100ca00a4027807300ea02bc045819500ce4cdc3d587ad0f6e201409980d107c7067409280e501ce0f742e786710aea20f43208139026e077c0128a25042a2a2414985b9155d03462538441092a0f445bc408b811603421eec4a7057e127415a84950946039c07181fb110d086e98e8fd681a3013407380e5237600a47d180d102fe3df410d92868687196c1ef84128437460c3db9207026613f477c8357104a0f7c7dc40d181ce03948dd8fa3024a03840338cd518c626443d580252306050419a8f1b018633c2045c19d1efa495c8ba8ef880cb1104057804f00e601d425380e5092a039c0dd81c300ca1eb442b808b1ec246ec1e8883d1f72196c20983df1f4d022e03287a9240a190c3d581c3037600a422080af009e01cc03a8549032a022c068933704363ddc2e78671107a09863069203044a3d7c92b9362844b0c942ba80e5055a12540738127245a009419f85eb0b75086e99b9183037600a425380e5093a125425180e723760f4441e8fd7240e13f491d83e103eb45d478840d1a306070c0dd84a701ca038424a80e71eca46ec1e88fc5107a0c749038ff30a0a097c7c2819d1e46318c04080d0811701cc045406580e60194045c04d26b10196014806480eb129c07280e1092a039c76e8ea520023fa40148373063e013403a808b03863dcc8dd83d107263f3c63f8a8701023ca494380d1a3061e64060833481173b7475290011fd201d402683730052129c07280e1092a039c0458f73024a46ec1e883931f9e) (ReplayFast.packedGroup 6 0xc60189169200905160bf81e304ca0514914815283cf0dbc1ab40af81ca039c093805f004902862a3803b244a4802018c0a100623b841fd82bf055a075425380e1092a039c04c8093007e0f3a050c0311dc20fec25380e5092a039c01e80af06763fbc0f38f93057e0ad40508f0b07c207e491340a19d52079c7c9833b1fde15c402280a101c605fc00087a90c860cfa19dc0450142079c7c9805d1d523c2c7a9833b1fa600bc0f1817f00ce1ea432187ff02a50cee02e8ea9008a3d4c05081e71f260cec80a856511863ed219dcf531e163e4c15f82b505760e0c0fc8fb504f2078c1328d8e8143079c7c980311dc200f41b483d5008a3aa41b9837d06f23fbc80a8fd31ea6017494b8f0b1e5a00ac4038173067602847da48078a9e0ab415d825302950f560188ee1007a049407280e723760f5401241e783ce3aa21eac3271fa60dac7f741e783ce0394073837306f23fbc7e9805f2375079e0f3804500b6017c7858ea91fde0f841ea8fb5032a2dea401c19b00010f560b9819d202a158c91e41e780623b84073803d07f6125425380e5015f46ec1e79244806301fc0f38f0b00620f547c940319d52079c78583fb00fe02bc025814f00ba00c2400c47903e10f5602d80ae83cf3aa41fd84a7092a01fc1ea82bf055a0384400804f03b2017c0f38fee90033e4c40081831f69200603f8803078248a4400480387f6129c24a83d506e60df41bc8fef202a3f4c2a69321001602ba400c071008e3e4c7a9811f00520f043d587ff112a142c3cc80bd1e591ffe1328fb48f7b11fc234835e8f6b078c5d741e787c2079a3cdc4e702011e5e02e89ae8e8f0dcc6b146f78a6a061c2cc46e58b2a45dc8fc46858c5a2fe46248775189918b63168c010f1a315a316c77b0ee62ff22e3c05b0acf07ec05a4541a012097c7c54505893a110615a91a08867082c706440b82fe3e2c1ef8f8486c705fc7cb4343838e09761f283e11fe5095e02f931e83cf2cf45cb80831825071e253849d092a128c7818f1107be3c020dfc3712439048e09182ad01c20ad40719028835b038c5a684a7057e127415a8495094607fc5bd8b6f014a3c0c78889c307be017c78041238c9203845968009009e002c15f82b50ce2048c5c385f90c0217fc5b6814916f2020c07c8eb900be07e476381e316dd048e8cf84810f022e12090c2ad056a048418d8b74824303840718317023503e66bf8edc80670dcc99b40319f263d4c7f78fb5200a15c41b988c28013013c0048e8300b63a447458e9504ca39fc0188ea903920ab415f81d905760ad413c8b8e806300cc01886591d5900c602780091d06016c74889f9006200cc324804f00123a0c2e785750a923a2c02d8e91056a0aec74a827904ca4aa45b9819f01f206ec745805d1d3a016c7488e9525be1fcc40281df0e8d03e600d80190b9e002c15684950c1a20740a64033809e0024741805d1d3a016c7488571008a03e474a80331d223ab40f2920a81f327e474840338062013c0428369072200ca064c1e51222097a042c5490032006c15d84a30aea079a019cea10062013c0048e831d16016c748805d1d3a39fc253849510e245ac75a8ead0aee1ca433888291d320f441d38c1a8063013c0048e831cfe00c40ef803280633a0c02d8ea5034e016c7488181008a017474e857102ae1fcc40280311d52002c04280878cd60862019c0e3016900260048e9d009e017c74881e31d160ad404f82bf03f20aec74a827904ca2ea2018c1c90cc20862004c04f01c61104745803102c6002475080c907c206745ae8bdf1d4a033c1b88c2508da3012004c031088200240f48ead0b02077c18f8e7f00e2013c00582bf055a0aec019819d1d4a021c2ad862307164a5c0ec80ed84a60532043c34f1d32021c28883428067013c7458e7f008a3a3c7438033038604740b980bd0f261f8c0988e948063002473f82bf055a038c01881d31d1e070c0c480eb9922029466b40c99cfe3a3c0e182ad057e074c75083e1172d00c6220800903d23ab40ef910b009e3a2c18f8e7f00e201140758ea50ac63a1c05e803101923a841f08371121620e2064c441001207a475681df221603ac752825b0b02013c745834f1cfe006c0648e990a22021c8c78ea90b9e155431f922d0ea61a1437d86e51d6903ae027800b00360afc156930708160762064ce7f009e002c15f82ad0576188c1c5929703b23aa47438eb103924bdc7478257031226a2004d1690011021e74c86730cea3aa47528511231d02160dd83628013013c220800902ce3a2c18f8e7f00e201140718ea107c22d744858bdf015203243de879900623a1a004c43307f6013c2208e8b063e39fc0388e71008a035c27d8e951d0e02f401880ed0f2600243cc879b0f6a200493087bd0152029c1f683e907de03e47568bb7010a03ac25984af010d03ae27a812110f1021601881c701d60212090c5811012112c06a825b04ba05ac3e38173037e08640d686490b8e1902076c0d701c2038c0908123127a28044ab80eb01da137427a80f90f8e21e2220c34f013e10d6030804e88673a841f08bb08817173c15a82bb0a924b7491686eb04f90f8e2a485be86c7070c4638e8e868711748c78ea8867f055c136c1df0169089618c8a6284373f141ef8fd683bb1bdc13e418b87be00161d3800482db129c24e84950946)) (q (ReplayFast.packedGroup 6 0x6c068803101c24d0c29885530aaa17f41c98123034603e46308cd301063452131c0310ce61924068857d04ba3fa47698f851e923f947fd802906fa26fc940425d81a200c40b6802904ba0fac7c78f4f10e2408212ec37500ce1ea414092051126167412e8f3f1e9a42f47ad425d8aba21bc7cf88c31f8105b676e8ec31d8e3bb41ba8870810f00c43398649009e018402d8189008a034403a808700523b747618ec706ea158c054c8c31d95021e068804f008a0624030805b0c9200c433980750016021c1f58f8f1e9e15c44618fb0810f148401886490b9e013c02280d1093a0ad41ba856300ce0a0444986470b3a16643a685370d121c8c7de40759fd23b4c7c28f491fca00a41be80670f520a043218893250216747fd871d0d123fda030c189009e0114068803100ea01847f48f011da601c40b283c10f520a0432187bb112649947c280870152077c0f48ff30b021174339816c831b0ab424a80eba3c2127415a874c810f3c040688ed3006205941e087a90c8649947c2828111261eb44028555009e002c07585cf0b02021c0b6c0d11fca19b42ce87231f4d059e8af8b7702be2eb20b2c37d02ca3f92075ced31e0200c47f9825d1fca03ac0b2c36906f606347e240eb806203441e0828111264b243118fc480c300c403a8189009e011400580d100c20dd42b1843501d600a4033923b0f521eb41409205100a224c0b38165038e3c3c311921482cb0114779886f1e2a158c01885550036034430b85cf02ca48b4131931282cf013c0188555001603441f083ef02ca3d347ab85cf0b02021e339864103be057c0a481bb010d059602280310aaa0064437816502ce053c4fd80d100623f2c80490110b9e21d4944900c82cf053c4fd800b0036034401886231fae3f7c2e786730c8218f4916815f0dce4ad43358d4e82cb158c06881c081d7158c1ba803101ae39cc75c80eb0f561ea48c1920506ae0d641f483ed07c23b5c311922b10e63b42075c8031d95032e1cf80898a72481a030cf4f00623c1c76e804f00160fac7ba90190b9e0114068802900ce1ea490280750aaa062400d886f00c240842c0922d0d12407404481df08ba19cc800864707c21b9c7d8871f18550226018800b07d63dd480c85810b9e0114068802900ce1ea43dd80710aaa006400d80a901120f840dd9001029219cc053c15f0c81022601885cf00e200a406882ad092a019c3d587a90f5a1edc9028805011221bc10c839f204219248f0860a80eb0624027804501a200c415f82b501c648bc50d812300ce1eac3d491b3240a03ac18f807503be07e40b381ff02be029c7b98edd1e0e3d3c08e914f038601c43cc84fd1922032c1ac40a7863e013c02280d11436019c3d487bb240a48bc2b1835902ca3bd47628f3d00e2029c06580cf13121e4a0b2c04f008a14ec0688d7d0ac600c406b8f710cda39cc75c833b1af63b5a075cfe902da21b47b24075809e03ac0d18165008a034450d80310312048c03387a9240a0a642b1923b00ea20e46be8f710cae3b9203ac0d10062173c32086490ce635f403a806a8533013c0d18165008a034450d80310312048c03387a9240a1eac8d980191ee63b747838f4f0532453c7ba886f1f9e151480c902125a64072091c04f0016048c429c37507d720a41b9900082473fa450b8ed281d748bc0c4804f0016034401880e302460fac414816d1e0203ac666482986ea0dbc3118fce87d703440c48a1b07d6129c24e922f009e011424a84a300ce1ea4902882916de214c41c8f6890a7013c0228a1b00ce1eac8d988530c3e0824436901890a748bc027804501c603e47b881c301d63c1a41ccef5105a3dda414ca1b19ae339471881c3041203e2352c3ef24750fae0c48123006248bc64e867301a22dbc917804f008a038c35280f919b232540e183eb1de91a96104866b1fd23dcc7e7836f0141048e02780d10062038c5bd81ad169a2dbc09180a517063c1c3368f028be70dfc1a44189809e017c0d3818888673e3c7cb92c91f01102e1bf818c86c7173c2bf86730c81098e29b86891e25062602782b500ba0afc02f81f901a206244e18b6e831b0f0c8b64189856a013c02e82bf00be07e406880310b9e15fc091864081a300c4068818901a205cc0048ea5100e063474741898332359a068c1730a9206240928807009e006c131857701a2173c33886a525b903460b98189100e002406881951f7103460b98189100e0024027836300be034413185f300b610cc1f7840a8be715dc2a483690acf1ca42e04433832a3be2205c56902e6062440380091aca00a402780452635098e0c48173100e002413181951f81098e0b98189100e013c15f82b501c6098c2bc857b0aea159c03043e3857e0ad402d81ff02d50d8e0bf8c6684c706240b98807009e002c98385490036002415f82ad093a0ad415d827d10520f8c96e85c104c607ec8d0836307120c6c3aa840b086636e21f1c1250a920aec251872b0d2614c42f9848307c520a600d8549057e0ad415d84a300b605ac0ff85cf25ba48b43958692900f00f440341899ab60624747481d87221cac2e148078aaa07440a447ff879249121eac2ad092a184430785510e950e0e07280e70a5214ac012433f8afa19020a9c1df02a50cee026802f00ce48ec3d587a907da0fa48c19205264e26f20a9c64302ad) (q (ReplayFast.packedGroup 6 0xc40b68f631e3e3bf429d804700ce1eac14091b3112604d42cc82430ac2157c7ed8fdf02463f5a0b6c03d002203444aa866d01a205b43d5800082db03449a491b30a720ce421880d10062498c2ce85610e1e03e478b8f39026a08cc34e8f350aa2492a07cc0d10b3a1c3c9318561259214e419c8327006240b407c8f771ef63de4091c5cf0d12154491640f9a36610c429c8587064e034401882ad092a04d405d82331f723ef47e085cf24a9035e0719240818303440008061015200f401f801100a2000c06882811126030406b828111261eac8c1832701a200c47c084331e3219b42e7857f205a498c7cd85610aa23e7c344853081af03441408893239903067b18f5f0a7219b42b2859881530144001832700c2034401880e501ce02bc060839f079a035c07c80670f561ea48c1864323fa3d8c7c081251112009402e80a881f303940738045009600940928f5e81af018402880c100060c9c05780d1025a068c07c80d700cd03e601883cd073e03443d582812306224c8fe91cd1f01035e07280e7008a238401240c1a48a0182028c00300c200c4017802b1e3e0e04455400380c2034401880e101ce000c0288027005e00b401580c10cda035c1e6812281af0384073809b03a23c5a060c0f900610146068803101c2039c06b80c1012a1ffc04981650376074441a805100d505961cf80890199030606b80d101821eac0338103808a040a060c66d00fe034401884a701c2127424a84a301ce460c8d9816d02ca47f41cf809b0376074443680c11ed105b60688031094e038424e84950946039c2a983cd069a026c22181bb03a221b47b48f79009a158c29b806724324c4a0b2c0d1006203840738123a6ae04860e8809281af00c4068800b007e00f409180d7073e04848c180891f8a03347b1866d1af9048e01e803f001601fc06884a7093a125425181bb0242460c8d9886d1ed203047b14121a38e040e07380e3009a012c0238d8881af038404c40c18a720c7406880d7009a158c033923b0f520a04902889306b2048439a87371cea04743ca40518f3e21b2001c06101a20144093800301823fcc2af865702064d24964410381a200c407280e71f8a0c9401f8025010e011428340c180fe034401880d701c2039c02685632476019c3d587a90502460c8d9920511260d640818e79024604847eb80c1079a21b40a9c1bb0135048626f85630a724c4c0909206824739e426f856300fe034406b803f007a3f5c7bb853926764c4c090c395264d040e06880310cae0f7c96480f9007e00f49ab40f9a48a03361e483cd1f95000e093803101ca039c0138003005e00b401580c1010e2244054805b004a0c9478f4087894e038424e84950946039c7b480871f89030607080e71fae021c7bb40a981c2039c77e8ef5010f0f3403ac1d1013501ce005917480a301cc02582bf056a07ec03080d100ea0144005802700ce1d941ee405180621ffc03a8ff301a2129c24e84950946038c8048051016a3c4203ac5650096034401880e101ce079432b825f117a03243f987f709fe14e40dd88a1050218a4033802701360f241e6821b1f9501ce03080d100623e147cb86571afa3d7c0d3880680c30344018804f001601140c4806100b601cc03a80871d8e3e147cb8029266e019c7c582811126188c219408781a2013c030805b00e600c40c48075010e02a4014802b1d7902a6027804501a2019c3d4864307b2079402780450aca3d5c4618fb8810f013c0228edd1f1e40640148a1480eb013c005812300ea0fac7f4407586ea0592039c189009e002c018807500e6048c41481651fd101ce03080730062173c027805b03120114068808701523b4c7c28f490052019c3d4864307b24a040ef833f1ff502a6068804f008a0624030805b0062173c0398075010e002c2b180c11d8602a476340c18ac6027c06880e30052019c91d87ab0f520a0432192051126030479f826d07b103062b1835909be0c7c1fd80310b9e185c06880d710de112c06083d9246a077c066833f1cfa0e5c3118fde81830344018862303823e02043cfe91dba3e3c7a780290ae221c403390210f52054c19f407580e600c42e7804f00c2016c0c480d100ea021c0608fe91f1e3d3c438833f204103060c4806100ea034440d80d1031201840398075010e00c42e7804f00b6117419f80c11f0a3d249408ffa8183013c030805b008a002c068825d0cda3e2c7a688712021021e027805b008a077c0438fe91f0a206c1ec4087809e01140438edd1f1e00a42b89328810f013c02280870cda069c5c140879dae3e2c01489bf07b101d63a3900106ea3f92039c0310b9e185c027806100b60624022800b01a21924339826301f201d404381df0c6e214c068804f008a0624030805b0c9201d428c80731dba3b1c0b6856307b21a243218ee9111614dc2cc40738c92013c030805b013e062402280d1094e038424a802900ce1eac3d487ad240a201403980c107a20e4c6018b3901060862060c04f00c2016c06880c1034e2dda060c04f00c2016c0d3804f0016034401881490c0607c4238812080e70c7c027804501a200c407080e3245e068c5b68b4d00e62dec5bb88df165a2e2404084e5240617fc19e83010f320cb45c38b7d018212fc213843b10b24574464810310de1d5a07cc649009e018402d81890032) (ReplayFast.packedGroup 6 0x104c7c2805b0685054e0a9802900563af4018806102a600b401781f500a23d8a10ac63d031a182a0fac03100c2048607080e7024101d6016802f01c2039c05d922b1ec60f2403a415380c200c40a987ff042a054c026834f00c2000c068803103ea086c13180670f52481441c825d038e0d0c416900884bb013406880670f56460c01880e101ce48ec12e85690376026c1cf83cd26763f5a131c0e304c3016c920421b833a201a0fac2bf056a038c0fd80b503ea0d3c91d81c70686086c7c5421582a600c4001854901a2173c3388575042a182c306839f07920f340dd81d104c600c41e683c90aea19c42e7804d01a219040ef826d03ee0984050815f1f963bf41f08b7a84db00c41e680d1009a019c05087a91f02190c3d84263809a01ac7b180670f561ea48c18643240e13f491d83e10c823bd40ef81f70f623d7a10ac03102a6018410a4261809a034403387ab23660d3c90080a109fa3f2c130923a842b038407380950c12024a075c5750ce2173c296852f01d5054e0188003009e006c00c81530b9e19c42ba80eb042906362e7818c842b013c018800300c2054c053805b0a9215d42e78671009a034403387ad100a1ea4321860d037619040ef82150f620c647be40a78aea173c33882bf056a47fc02780190a9215d400d85cf0a6219c415d84a3014e4b7413186930d5a1aa41f3922f0c19098e00c85490aea006c2e785310ce21f9a0b3c0710fc9029e2ba86710b9e029c027415382ce013406880670f5e46f43d492050c86018401880030a920afc15a815303fe098c2bd826d09fa15a4772914f107206741f3816b0466172c7dc426d894e127424a84a3247609b478883e107224022136c3df07de0e447814153809a019c3d48643009e016c0a9826d07be097c1c88f8a84db013403387a9009e016c13641f58ad215c47cb4167809a034403387a90c86013c0018031010a07d40b3805b0a820354136c6431f2e3d5c2b8930d1f71059e1a7804f01c6098c0b381c7180907d60188003009e021402680d100ce1ea432180610cee02ec0fa82630af6013403387a9240a1d8c41c87ab23660d3c6ae862b02ea40d2131c34f19b6270c3d841f5809e0afc15a80e30b8d054e099923b0ad23e5a066c49d056a47b205dc38d069101ce0e8819e80cb0e7c0a940618016013c01e803f004e000c068803100c201940fa8073017601341368263053201a406687a9240a20e214ccfd7262e3bf2131c0271e62098c778426d9f723be4131c5690d49033691280cc81773f147918f651f4e151c05d425d8f561ea48d9920506ae13f42b492011eed03561ef8d8a80cb000c032857b0016013c01885490b9e19c406a406584ba0184005804f0062000c2a480d104c6002c027803f1f023e141b780271f2e01942b486a51ded0976030800b009e00c4001854901a207d40b6825d04c7173c338857501ab03542e78011002603ae156849501d618f212ec14f004e002c032821b1e023c0c8b58f0e8437012c0a780670f52190c902825f0a82495c7f9416d8016013c1c8816c83eb002c027803f06d207060b6818983120dbc1bc8fe483133f141b98fca82db19dc1e4841e826b097c0ab856f2071048e2a482ad05761a24392824f0d950356305808f0c1903362a3930e817f0e7c0dd809880c7002c3f640618006002c956400381a200c415f80e1056a01840018369115603341ba837b0fde3f140b2800b004e00f43dc8f1f1ec63f5c8d581ff0a763bf402381e913ea018c44287ab0f523e048d992bf21da464c09a844704b602fc06a8f44819b000c030803106d222ac0688fcf06f240043ff836f1fd200bc1b482bf056a002c4a98f29203246ac78381ff008e018c44287a91f1e4afc8769193088e096c95b8f4e81530e7c2cf40038006018401880e101ce02a47b980c183a200f404940a981523f3c794854701a202ec7d840a9806201b601f8051879a4912001c06100620384073800300a201b4013802f005a00ac0668f1f013607040e8806a80db01440018061006202a406081230312030401880cd064e0344057935b007e00f477e8fcb1e3e3d8c02380670f560a748d9806d1fb5048e030800301520c9c0688123015e00fc01e8fd70cae05b2091c0610006014405480c101a200c407280e7024646ec0e0806b20123e2c29d80f882473e048ba804b0246019a0e0c5532689048e4e18122818300c4066800b248902a6028800300c2034401880c10152002c022805d0ffe07d47c540a9818201440018031015206260c48f8b009603440e0917503eb3c0c4df8888838300c40c4c2bf056a4d741b140a9818214e419680d1015105963ff8030815345d44e180a9008e019c091c7a90502190c44983d9086502a677b80a901f3012c45e40c180c2000c19380af007a017c02880d100624d240608f171e4a4b241e48f310b9e4d6c3398ef1008e02840dd83d4818303440018327015e018401e934900be049c028803100021eac8c191b302ca40b406085cf239601ac806886d0aa206ec307864901f101b64368551037601b2060c05f064e02bc01e82bf056a45d40ff81a904ad02a6253849d092a128c0fa40518006018406880510152002c01f803d018219b4091935b02da14e49a492c91eee3cc405d8fb882db3d8c29d8fd70abe4d242cc41238cda00fc01e832701a2)))) (q (q (ReplayFast.packedGroup 6 0x1cac1288eb10cde08fc67a40518062152400182ad093a0ad415d805100e615ec3b185bb078a05d439482511d623a3c74a874d063608fc18c8dcd1ba21dac6e7407380a200c42a4807300ea002c022800301a200c407080e700123ab474888ab04be3a6403887f1079246cc04d81bb03a23a3c045c03b0a8e480203ac0d1000600c402788ab00ea05b403840758062013c45580510a92000c068838306960f1430583c900e1014601886710cee000c028804f11560ab415a8e9d1d423ab474c83df06d63a5418d83191bfd0146018800b00ca0142038ce9d1d423ab474c8e9106d645aa032c0e101ce024c030c60301290146004800381a200c415f80e5055a0ad415d84a301ce000c030805106d2019403a81270af6029c038808b0cee062419291db228e00949a1844300b61a4c0ff8729035a02840ce81e9049e0c6c77c81c72539022e018806100a2019400180750af60da42a482ad056a1d8c2df83c50636022c0af80a9245e4542054c36911560702045c369009e0e0c04540a786d215242e78671010a0f14027808b8c1622ac1e4818880eb00c4001805106d2152403a867100e715d4042808b0b7e01cc0274075806201840288065014e01c40f28074814f3e141b783731f02188c7c5407580620184028806500e20afc15a81fb00ea028607180b517620d0c0e383ef1fc901d602880650062000c03080bb00e2034403a80a106de22147c240a1910a3e02038cff306de0dcc7eb862320110196028836900c2000c01882bf056a0c9c2bc80af00ca013c022805d03f20514038835f138612745d880a111d623bc06882b50576117c3b38283177e2ea409a87f10fe61efc05384a7093a12542518ee51e223d5c0148166814f2ec42bc80d101c2038c2b5861b0f8a0c5c3de811a81433e2c77b83e51f2d01c61938061015e0194027805d0062000c15a82bf03f205144e1857900a20da42a4849d057619dc2dd80a11e7e3e5c394876705063e7c7be826900e10286068800300a20c9c03080af00ca013c02e8031056a0afc0fc814500ea15242bc83690cee16ec4e1804f008a1ca444c813480cb0194043c05d01ad0196018832700c202bc00182bf056a07e40a2832700c202bc4e182b5057e07e40288369006222ac24e82bb00ca281c3fa90550ece0a0c04383791dfa3d147ef83e504de3642043cf4d202209bc038c7551b31019601880610ffd014603080310006034415f80e5056a039c028867700ea019419380af070e4c940fc8363138627c46d48025008a1ffc15a82bf03f2270c4f789f300ce1eac3d486430f761964253849d092a128c7728f971e221fa47ab40658062000c030805100ea02ec33b81530a9203447e28165009e006c00c804500ce1eac3d491830c86019402d8f8504be3fcc2e785750c7a19040c681df0c1602a40ab4065893a054c24a84a7094600c4001806100a202ec7e281651da601d4068804f008a019c3d591b3135a3da43d791bd0f52190c33b8549014e3fcc12f8f850af606741f383e30b7a08cc12d870f05363e9a028c15300c2000c068803101c601c40668fe500a2086c7b2802d010e3fcc32d80a11f8a0194022804724823c02050c12701a200c407280e101ce0c941e680250136011402d81bb00ce3c043d681e92371021e06681530062000c038805104363d942bd812700c2152406885cf0ce2021c7e28325079a14c4075860a810f040c032405182a603347f2807100c200c4001854901a20ab407082b501ce3e140258051024a04b40e88087013600bc7d3839f00ce1eac3d491830c86481c12f8f6d0a863fcc7fd8ff70b9e19c42ba86890cde0c64298831b14e9014606681531f0a012c0388061006203447b2806500a23f12032c02d00ce1eac8c180e101ce0284032933a819b01c40fa80d7064e018405780cd0096011c77b40cd856a0c9c03080af057e07e407380e503ea0094092838300e2000c01888d30af2034495480cc83eb01c4001803111a60c9c03080af01a20afc07082b501ce011402e81f9028a270c06681d101360e7c0fa802f00ce1eac3d491830c86227c903854109fa055c77b8f9709fe19bc1f2862883eb3d147c08fd71f4615ac46141458af214f2066c145019a3f2c2a0802f137d051607080e71eee3f5c01680a100ce06ec3d5809b23064cf2066c0e101ce196c06681bb01360e7c0a2825f0fe61fdc42b82810826019c1f2802f1df905167af8f81005a360c99d40cd81923d7c0508f8080e301c4068806102a6013c0fa80cd008a006400d803100061524769802900ce1ea4321814500b63e1412f8ff30b9e19c42ba8214828b0afc15a8f01014e3fcc1a181ff25c901c6068806102a6013c0fa80cd008a006c01880030a920afc15a80af00ba4c840fc922b00ce1eac0388ec71d863ae40a28eca80e30aec15a827901c609747c08f3f1dee0c741d38071120a2d6c3e18bdc84bb09b412e8f4504c63bca136cfa31df2098e1d387b484bb0ad415d8265028a09e477e83a717b907d6022801b1fca3b5c057805d00523e2c7a68f03028a3eb2066d203073e013c00c801b00c200c40018549057e0ad412e81f50af202bc02e81f9175a270c2e786710c7e14c4066885083eb013c0228153000603440188ed3010a00a403387a90f5a190c42b81f484bb480c1c7800283eb01147f9865b04be) (ReplayFast.packedGroup 6 0x13348f185f50acd1a5e73386971c390e0e3d88382827b0b8409e468b84a621cc34586c48ae721cc2b9824e90eb0c3c9664873849e156412943838706387a3d8c76f0f6121be3ef82a490db233c3ab47f58b6e069a2b0c5610fe921562da868290a715442a5867890a34164827819120bd213606c87d2907318cc3b045f18c5e17c22b0c8390e6a158241cc7351cc920ce27791668f7315d43dc48298b0a1cb240dc6d901d7109427180ea8fff226c44747f59c361fd470c45678e7243c404e84ef0afa159a3fac7711c3d1fce1a681f1007e074a3f8c5230a5218f23f7c30906351fb616f86c10c0e1d223f5c57b0b791fa6300867a8fcf0ac412947e585aa458a3e2c36d20f51f0e319809c80c301840e947bf9d2e065c75347bb8b4a14c23dcc5770ecd1ede19584a88f6b1dac58247b18ed2386a3cfc32b267109de89c82768a8f1bc487843bd877a151a3cbc7010ecd1d9611386308e8f0b8c2a047378c02035a39ac7750ef239722f8c5f107351bde241841c8d7715f438646a58da2185c3ab46978eea398a346c5d90e9118c635b862785c6094a2fec6f124b21d2a2e5c30f0de209f22e3c6b702c9167e35d813f04a9022e04e862f011515ae30084888acf459c8f0413d827a093a02dc31509de016a2b0c78b1cc1151e731878b1cbd1516081811a8a8317fc8f1453d8b6a19ea288c1af062618dc05483dd0b0a2312283c48d2299140639f81b3058913fe3938254894f496407a42a382861aec12a40ad8b6a0a8a055c0ad0155128e70c877d1c35121e3628252889702cc0434435a482123407a41318bb20f3a046c2e1026203d4127808d25dd10ce2e781d480b7229c02d8086884f145496142bf85720aac15f83e4815702ac012441f84561a4a209caf115ea14c21f7c22b0d5a47721f6c6ef21b50fae3c28d4686970b7c267834a87cf18dc34043978dfe0e5a1eec1fb07ba07fa1f2d17125d20b121f1c5b70cf50f7602d816e87b316cc34043d5862621321e5c22b058903ee06780fa8793146428a8708878b00fc1a643c3867a0f3a1e0d0f1067e02721dec7810f0a39721d0c63b0a610e5e37d8530871b1e046ef43898c720e6a1c3c6370cf5033609b80cd049d0e0e3c08e6486c7033c27180fe8697024407a434982d209ea1a1c69711050cee37586f50a610a8e09b81a8853b06bc0ea42998c6218d4298426d86d64a0a072c30501c9098e2b286f684bb121c1d0424385a64cca10dc2cd054508561b8927083eb0ddc93b41218aae04820f3c04d03cd07a6266931882630b841294037806e04c20e3c37326390706169814481af0b8c06b40bf85aa02fa0d6c0590f61068e01c902c831b153c1f34189830249920bac05710dd05b61f786510ad207a42e4862882cf010497b416589a24a520b0c05f21d9056602091fa82af0c248f490d50e99054e189863b02c223120a2c4bd269904d60ae924c824713a4187874c82430d142679304820718dc04e40eba3ce03fa072d16f0635035e35b8748819b0ae4154813703a9030616f90a304a102fe25f80f08177180c0ec40af8c12478a054c3130c6e1d82053c4e50e9a1d7c176861721760402050c6ed0d19022e18a84ef013a1d34319868c810f0c549484085877a0f2c25440758aa22082039c5c90c4d01c602583d880db15dc2b340658afe18f2031d0f502ad0156193905480a309940ac40098786182a001c051064e000c068803101c200240318369070a0e241c08ea11d4a3a64336853900aa02bc013803d1d0e3a3c0398eb10aa2019444692c90b323ab42b085cf245a1a2475a4065a30646cc8fe80bf011501561c08e9907123a941c28ea10cda0da474885652436498c741888b0c861e5c0ef815700aa3a2a031c06d0006002401888ab00a2018c75291690fdd018e00483270a9215e403180af00ca0484280406d80060024028803100da3a9404380631d0645a47508327057e039415a80e7015e3a440fc81e313e200940428ead07ca369a036c003006200248b48ea111563a6402880d10b1619b403685390016029c44692c90b323ab42b0925f08be3ad2036c00300120c9c0688031015e0282028c2ad01c20ad4071902f000601b40388031001222ac2888e990a723a742b1805101a23a843369313111a222c9028075014f46cc01e8e871d1e475c74a407580060024068803100ea01141ab83e11d06016c050c0650242068c68f407580ea0f8406b8e8280eb03940738a8b151a0092038c05100063a92036c051000600c40048e9d1d4a01c4036839280e3158c001800906d20e2c0388e9880e740b4121930280e314e401883c901a203843ff8099007a06ec747808b2366223487140518006034401882ad093a0ad424a805107220e3c74e8ea100e619c42d185b70b664684756807107be049c4c98d3b1a6e1d543b48eb5253234e2039c00300a20e3c1c880d100e601c42ba80310b9e000c1c78e9907223a84004836901a2038407380a1018201d2050c0090a921cac2de819f024a074401e814d0c1a02843584073800601441c78e9900120da401880d1043601cc03a84790245028674a82ad056a0c6c337831914e901d674a8e8f00763ac431587eb106640b4743407380063ad4018800904360e4475080d100e63a5415682b5063619bc38c83191c4101ce74a8e8f07223a8415682bb0b72)) (q (ReplayFast.packedGroup 6 0x14c22f9c59d23aa19b481385f32015019639f873b1d0e3dfc7d285652592498c7dd864900c93a1e193873f094a1cf4161849b092604947438b790a6215742bf8e8f1fb23f8c38d91d49d1f14e4964859b0e3640ea745d02725923f52743c5550ab23a0c2b28f951f3a19848fb4e8391764b3c8154e7f9fda3f441b78ea69cfb14e429b8fdc86b7015c227835a90db1c9492740638aca018a17fc4e705fe476431287df10d935ee1858d7a9cf30b8c26192169cef0c243a64e75805e14fc19c4877805e066c2b19024902b196c064417984ca0a6c40a81790c8621da0bcc817102a490c32181789ce7096c32192348ae3012c0bf80668a1315c491941798d4e1424986417782f2415c835817720c105e60bc818f030643620bcd0df02f24402738d17d09e9399e16e87489cc317fc4c24df785ba15026e8c4b3095a2cfc6fb8dd1168a39845a382710f1e2cda732c3130ec139862598dd10f122d1272fc57906bd37462598df7095a2cfc6e885ff130a2d1c25592e70f1a2cda1cdc5f50735397630286bf0ea1395605290ba81df0b3c07747358ef61cd20dfc053037d33361738ccc81f70be407d4389836e0e22016c02d00d51f2602c87c89c63016485e4e1f854e09f270ec48308de0d9243fc12710fd37862a68de09c37110c1294e1989b613745b54d8f9b1e2d42707c0150016024a1e6c5870a610f161e683c49c1b418c1b690649c13444c1b791189c0b14541b2401d803a003c04b4ddd824a37726ffc4d10ea137de25884b31691050604a8141214623aa6e8c4b3095e2cea6c8cd910ee637426f4c9090812240a3dfc7bf032a06647d94de1807e4b1a6eec12903a936be25784ad1c09362e25784ad1b5d2d366c58b4c9baf12c42568ada9ba715543094dd1984210246084dcf8aae49ba6e6c4af095a30526e3d16d068a155c12a4b95972a2fc26c8cd91181932062a692c698eb12c42568e0e8f6f1b5c36f8e128d1712cc25784ad190108ae36b8c7484531a2c11482bd04561eda6dcc4cf079d067e092819e9b23102460e4d8f97520d8c5da4c83896212cc2578c829b172d3c1088b569b13216c21c4c89896212cc2568c88833f049c0cf4d818f9a07026bfc55306890f162a983c494030c3c37d8a009afb1f5c07f4d7b872e1d9a667c73b044e4b62428cccf1af64a4c0bd819310a135ee667819b030a2142667cd7b199e05dc0c788509af7435c86e4d798d12155c3624d6b8abe16626b3cd6b16ad35760a1854b01812e565d78207172933465b78bab1aba359c6684d6f8a4214543624d6d96a22d5c1058b4c9ad72d3c1038b50839700a40e5427385de09ca6b4c2f721ed359e1028b749acb05fc0644d6384a61a24243c873090d2dbe6b18b8b04222dba228c4d708a1358e103820b16d935761028b909ab724f435cd2b106c51aae35586b89a8f14b428d86ca8f630c543d8498589922612122c0d90186091449e4d39899247ac3a54cf58d3a242a672c12f21c1336e2a485510e59318e8e18690942f156436348839106285c6f048838d36318a0fbc1f704fd13b618a80e10e760ba4441400d801a13b266cc00d001602c266bd24b0e99333e87f817920d133363038c9d8d661d223d8c0e30e7645c43d8427585f20a1c11182748d231a441184c958446324617c827498ff13248c240f3859e12e407944e18d7a094a17dc2fb09c1319e34a890a98c71a646ee4c6185ba4b12601c22312152e1616e831a84e30b741cc4249858e09220f0c1e104e12de62c1920e967316d49a54b058fb22bd60d582cd0f392bc61688744951715540d444a989e212a22f5c2e70bd52a1e17382c487d70fac6854a6d8aae1b2a512c13b03411eee2d687ba94371554305490b859e242c49e40b38bee181c1cb4017803a005c0594a178d3a395250ac2d90fdd281e17b8dd68fa70bdc11187d293df18044828748939f273c6e589ef1b8d273e50389ef139d281e70d82891bd12806117827a848f088c123469782ba0c2c46244e189c21a5a4fdc5d90d2a1d12057c2e7015d27e637b8682827304e40d447ff8ffe17b24fac125024e0682443c88715f50e6626483989217030c48549f3816604124f8c5ff085d27be142828d1bbd273e1498df683d30c9419488c303d126b626689ac938b16d40d3424b825a092a4e1c2dd233126fe264874a93730b743f749af85ba1d2a4d6c60513531acc2174797861e1e5a4c9c4cd23c61d2c2fa860525d926262bc8530930b1ad421744ed801602ca0f9c30d09d9051611187d3028904d6116813480fb07cc03e42458f961f3c3e3880d048906f60de87c6930700f44abc54f029510ae11786ab0855254e1819190927b0b3c25c80c301dd0d8e17c83629223010497d4275819e138c13a913901fd242e8bc82488897007400b844a8d731ae4298490583b2075401e930a91e7007c008809491d700f412743a18c720e8246fc5810c79234e00a800b012d230e010801301251e6e180879a893f131c1eb849f0889229e75987431d55226604b80f491231a5412a48898a4e147c38448298b4220a2443ca6d0ede2c02046c4cf0119221689c827084c307fc13081fa8eaf155430646978dbe1d5a0f7c1ef2499128e16b919887971cf41e5445b85c6485a1dec3bd0946387203ec07d08b50e0e1c18696910745c426880e10912159c2e7809c8f63) (q (ReplayFast.packedGroup 6 0x1a842ef8d60846b3a9c75586611d36129424987390c2e4724751867d079e0e946ed8e4b0d420cca004c235043a06740048ea70ac605cc34f8e9b0a7243cc0048e8d0f5e08d410e819d00123a9c2b18e970e7e1cf415782b70e76049402b817524ce0d6475b84470b0a1c34298831b02ba0c647628a8513da189475747af843a06740048ea70d3e3a6c11a85631d2e05cc2aa85591d663a0c446918303463a2234fc235043a06740048ea71d2e05cc2ad8e871d86161475b871b0b3a0cd6445920502ea3a320b8c2af057a0e2c0b84235843a06740048ea7069e0abc15e836906da484474d8ea302e308d40694009869e08740ce82af057a00240b8836906e639fc0699003046b110c1298ea882e308740ce8009009a05c442087b3066a00ac7954171801208740ce81711d0e161481181cb82ea3d420b8c1cb043a0674004804d1fa200bc19a87a90f5e08d490291bd1f661cf439d8f5102ea408c2c2817104b611bc386433582e601a211acfb302e61ea43d69205100a08d4811829f20363ecc15782b70e760c6c18c87551c510a7e39f873b0b02191c34f863c846b1cfc39e873b0b0a3b2c382844702ba26f42b486472035072e10e819d00121cfc39e873b0e1e072c2ae856d0ad2408c80d870502ba191a0e5c70f043a06740048fb3009a05cc0e585590ab6407c7e88715005e0a7a0e5c70f043a06740048fb3009a05cc0e58fd1005e08d480f8715053f408c7658447053d08d6017821d033a05cc39f873d0e72285c3628137086201a43d591831cea0cd480b839f0c25072e387821d033a3ecc39e87391d0e161453090228013013410e81730e7e1cf42b18375046a0c942ad8e87245a16140e58877259e002438d8dfb2079002639f8739251e1674324866d23aa402c004902690ef072c1ba862391260a0440141cb843a08d474385850e7e1cf42ad8325245a01041ba8563009a05cc7dd8fc30cae37d42ce888b240a0d5c1ef8faf1196188c76781cb1f6d08d61ba8563009a05cc43b82351f49364e017927490ef364c1ba804d0cd621da6c9c3750ac601340b98ec71b2626f2763c8410f6601a40158f209b27364c7ee821d06ea3d1c223873d0e7605d47f187271d8d364e1ba856302e6364c7d28ed1a6924b3a6c9c17306ea01346c992889d971cf439d8ec78b0a1c0a762c73f0e76191a761c73f0e72192433686611d4600247554ebd8b06117c3814eb98a720dec135445983a2184a0c4c18904be1162754cea902b111668058fe708b23c12754c04105820abc7544eb58a6a14dc815900f08163fe2758c599243215c2756c7a90502481444985090b3a111c387870683f31cfc16082b70e7615fc22c81f90c8d3aa6465862303b119460dd8e87009615fc80d8ea91dbe074480b865101913aa6743857f203606ec02582c1055e01fc0ec80c90816196c8014ea586362062750d2130a11089618d822493131cfc39e832713113a7639f84a50586126c2498fe31f920c9c5bc4e99805200ac7604dfb8ab61cf439c844301a61b141c5870f20263cec334802b24ea16723e0c71b24fe3dba1bfce870ab60c9439f84a50586126c249812516f215fc1bf903b0c9601ba1bfce870afe0dfc8138f990a6a012c459836901a6110c79987c1206d0dfe196864b0caa294c803837f01a6110c79787c1205537d639c870f0e263efc2218d6e9be71cec3f84d9391260a043fb4d019c36034a1b0c3ab240d028e0058f2b06c2028a547c7191161298638a901f08861b12529cf8d1f063e242058f94949b012c45945a58b0616923fbc37b1a01014602583270e7e1cf439d81251d0e14c429985590fee29342d28f5d207a1c840284a4d8e7a1cec52647f78e7a1cec3fb8a4d8b4a408a3fbc73d0e760dec7f185a588be1c322bcc37506f63f221adc5350c96165a10ec2bd056e09e40b982c109361ce439d84a1034e3a8410e855d0b5216942ba857903f611841ad8fc31f423d7481d826503ca36546cb87691b310d6e1dc82b7057a09e4521835b05820adc0fd873b1f123fd41338a5286b70b0415b81fb0e760d6c7a08f9904d2113c5268df50c3a37ca1adc73b1eda099c3fb883f06b63d64529c1e5149b36546c986d51b310d6e133873b089e0d6c6fa8df30146186c7994a4385820adc0fd82bd04f23dfc7a18fab1f7609bc2278e989033099c39c873b0e3237ac337cdfb0ede37f22dcc2af056e0c6c15e82791d3a3eaa10ec125057a0adc13c81a70a9e3a8439f873d055e126c2508e870a620c9c230866f0e5616e418d8a431482296440c821d1f552066526836f1e8e3e947ee844f1031293674b8e8d04ce113c526466f834e126c250832708c20af415b82790cde290c5208a5314b33adc7ff836f1fc5294e39d8a5304ce09bc7a14a419d263e241b78f828cdf0c9c15e82b704f205cc1578369072216dc547831b0cde3d047d0831904d22902337c49b09420c9c230873b0cde099c529ca61149a1b5452c466f9eba404c132866f14a52a3e7bf8f431f5621c47e14a43893612841938461057a0adc13c873b14862a3c54d86df1f863e841328f5c9d431cf439d85770e521c1274ec2c1056e07ec7c48f4b1fea09940f283191b193a660f28d929d2b1c8c38b8fc29d231cfc39d857f0c8d3a3e39f873d024a3a1c2988fd10ab2068c80f4e878e7e1cf409283250ab6) (ReplayFast.packedGroup 6 0x9642e185c10aea02ec40382650e1619fa132c1d100120da412c82af0a9e17042ba85770af6011415b82bd1482296413d831b08ce206452140bb8012129424980bb02ce0f4433b83d684b30744004849309420964488927884b30abc15e84e081770b0415780ba83a30744022836900120abc15e8e7f1a0224420e8c04506d200240e8891101a6074415782bd1c3507462bc8e9f06da3a6a0cec6770b7d0116022819c82e307946744045808a087419380090e7e1294161849b092604940b88fd10ab624441e68b791f22074481141eb843a04942ad83cd1f2200240b3817f0ca107461198a8f1f6505c6022836906fa07440f581710336061c12c92851f050966092855b079a3dfa0f5c1eb01a61c5c24d8327024a124c39f84a50586156c5bc84430e3a40f20f5c70f0e7a1cec0c48ebd1fc5062638d8fa482e30c9c1a780090e7e1294161849b092604940b881670ab62444743916d01a606ec1e68b79046615742bf839f086207ac0c4903b088640dc34386a71152190c112d2811eb10626743855d214e012c8b6839f0012059c0dd888d1116143432181890b92192c2f64189869e062424d8327024a124c39f84a50586156c5bc840b00de4a047aa41eb94a63e642e4864b0ffe0d6a0b8c00903d63f740b88f832302017c0b0825b243e111c22f8fd91fc6157c85386870dc505c60a78565009607e47ec90a71116190c44a825b02e23d1c1378fe283d70c9c1a7873f0e7a04942ac83cd0a623a747d28f8303f215743e086531fb107460228327069e0da4004873f094a0b0c157849b056e124c15e81250a66164429a83cd16f2294c0e88e9d04f63e9418d8267063233da0e8c0d308863ad20cec045043a0da40048ea71d36059c488916d01a606742c885350a6e16342c78eab1d66180c35e8d4e833b04940228e9b0ab60f347498e870afe3abc24d832709261cfc25282c316f23adc1b4821d1d4e07440ce8ea283a30da406984311d0e15740048911046619542218eb30e261a1c3539243111a06042cb419d8012059c2ad82c1055e102c44b81d8808b06741bd8125008a0f34749873d0e7e0c9c298857f1d5e126c24984a505862de475b8009056e0af4746828304de07440c28e9683a31cec3aa8d0682b73abc74982c1056e07ec0c081d0808b06741bd83690ab2155428a8539063a0adc15e82592612011402f8e8d1d263aac7598e850aca07e475785c903d6056c75b827902e1056e08f868704de144c3fc815a833b08740ce8ea6843b04942a7898883a3079466e419d86d2028e7d980090e7a0adc39c873b057a3d4409f8f9104f2060c1328d0702e2408c2b780a3033a1c3c38a86d5203e33fc2ac84670d8906760c187390012341468188b108f608cc67e930b0d42407a0b8c73d0e76169209fd181113a0582004c21d027e0da4942813f001208740ce8e9f1fda0df41bd8fe702e23f2209fc009043a06740b9813f03a23eac7f6844d044a156427e8ff8844b089410e819d001207447f68fab027e05cc2ef8ff50c464b222efc73f0e7a48b47d582af056e0c6c18c8900889b00240e8821d033a3fb439f873b0c92195c46f8ff486673d2c11ac0490fed0746092821d079a15642aa8587044a074409f819d02e61cfc39d82350bbe0ccc22645df82e608740ce813f044a161c193802f1ea2012403387ab23063a3c795444d80be11347a180491b264b248e58fba889b13f4401828111264b248e59036846b400c7d7900f046a401a199c6490cc2195c31e9026844b089409f8009043a06740b981251f923e947e883cd0aaa15647ea8fdd046b198427e422583a2002410e81250ab60f340b88fe683a304fc004821d033a05cc09282250ab20f347d58fed0cda07447e48e870b0a3ffc38d844c83a3049410e82250ab20f3400483331fe206747f6813f02e61cfc39c8235073e0e9c30981d11da908d629c802f04690cce10e819d001204941128559079a3fb433683fb0e7e129439e84930bb20ccc1e783931f920e945448e2f245a19f2199c13f043a002409282250ab20f340ce8fed1f5605cc743855d26cd089609f821d033a05cc09282250666177c2c383cd1d0e14cc2f4865f0b3222344499183050211644018fa48bd33f447a8802f074a01248c545df86661764112813f001208740ce81731f56177c7f64459805e4b6a199c225027e002410e8173024a0ccc22c855b079a3eac7688ff888b30ccc112813f02e611642aa8fb70bbf4d2474144598666089409f8009043a05cc39f8739024a0f347d58ff91f9219b4967802f03ea223476a918323fa0e7c22c8ff0879b1cfc39e832707990cce004821d033a1cfc39e81251fda405c19385870bbd089609f8009043a067439f873d024a15747438333044a3fb480b83270bbf1554298422582e608740ce8009027e157474381250666177c1fd873f0e7a0abc15b85e90aaa14c41938fab072608922f4cfb709fa40aa2efc66d001208740ce873d1fda405c32d83270aaa208480d43338cce05cc1998fa51fa23f7427ec7210c461672199c4fd005e0e9411ac955240d04fe004821d033a05cc39f84a50e7a124c0928ea71d2e3a7c193858700be3a1c2988e9b0a6615542ac813b027e3aac75986610e421674446850d230608d475791cb1d460f3c1d283330bbe229c2f445df8e72177c70e8e4c8bbf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2415782b70e721cec198c31b053f496c19a40dd808a002439c873b09f6037c6918d250eda3472034c17501763f4406e806883cf45fc27a40dd808a120c7d98695055e0af423d82531baa3caa034c0dd0176408c7e8873d056e1cec15e81e70a2a1c0c38284471ea209e475380571f66011401787bf00d21ea43d69205100a0d642b4829f2035079e06e80bb204605d47d98fd10d2a002439f873d055e124c15e84a1024a094c2228f2b0296090421b801319e614c4753858503063e420bac0dd0176079c7d9901f204605d41988f9103063a9a198c7390ab21cf41e7417583ce02ec80f87390ab21cf406e90230e4e1b1400480451f660abc15b8353063611c40ba41e781ba002415782b703ce14e473e8fe31f4a065c393831b0e460c6468741e781ba0114397835b111a222c4499183240a0a041b38fbf1cf63f741988eb30ac600bc1358235137a079c903842509be0e5425a845486cf0374022844908be3c8474d804d06cd118690286430e7e1cf439d898d1a4a14c42c2857d1f063f648f986250359117e2ac80450e7a1ce422f86c508620ce475c80391d11117e39384611d6d0d6e2b1804500121ce439d835b0892166422f859a88c301343fb445f8efa1dc46ac44498ab2158c06e80450e7a1ce42248fc31f4a3c7439380390d8a10c419c882b240a117c7658f43088e015c1ac445f9efe061c74b44498336061474985590e7a1ce475b83cf8e4e1b142338eca86b701147df92f50663066c75941cb9a4634643508cee81bb072c05d800901ba037c198841b06a73ecc15782b70e721cec18d8319066b117c68943318176037406f8fb3008a002415782b7063605d618c8d0881bf02ec3df40dd879e072c324856d008a14e406e80df06b61654445920502ea3d0a06fc6490ada011438d819b066a165206ec6490ada0114931888b240a05d47a1856d0c920114931888b07f60c7c004872f0e761c6c2308d251346355c20b841b08d611dc6988d3b1a9a35146a084b506620e5426c844906a613d443c880901ba037c3c94461808a002439c84611a461db427d8d1c88c3002415782b70e721cec20d925b0636117e685876d1a210f3e0e580bb008a002415782b70e723f440c48fa508160f3c18d83191a12344420d876d1a150f3e7e88fa50816011400483ce8817066c74d43cf8e7647420e5c3cf0176102c80d80bb1fa2072c80b873f0e76117c46f8f9088bf199405d804500121ce439d844d1aa6354468f87690906353a226c17f1d4d072e02280090e7e1ce440385550c163b7c1cf8035089a072c903444d808a3ecc38c88af1ea1072e022882b240a072a205c3cf0ada0114004873f0e721c5c2058fd90a72113481388070aaa182c773839f006a19ac9709206889b14e438b856d008a19742ca888b240a05d47ac440b8e2e15b4022873f0e7602dc31e81df0b02102c445844d1f0614e43358594889b1c5c02288b4881701149028175081614e47a3440b808a48140ba86431e82016445980711d2d0f3e1e78653079e1cec205835b24f9102e022873b0eaa120c71f43cf81761d547d982af056e1cec18d8659063238921adc6d11d29074615e825281770e4405d419d83063dba05dc0bb03a200242a78147008a0b0415b87390e760d6c3b181fb033a1cec608861d18150d6e004854f008a1cfc39e87390e760494132835b0af605fc0ca8f7e86b7153c022873f0e7a0abc15b87390e7604942988a9715360c6c3b78a6283a300242a781470176011439f873d0e721cec09281d104ca0a0e0ca8fba84cb34944c68d230a621da42d08d2083a3011400487631f3205fc5bb40bb817619dc1c8854f008a002416082b70e721cec0a387631d5e3a4c0fd81e5033b36b46d4876b1b5502ee75580091d3614fc05d819d03a20e442e141d183a21ca475b41d19d663a6c022868703a23a2212cc5a70a6107463878eb3034610dc41888ad114e1a8a0cec009103902ee2a7804500121cfc39e87390e76049433a8eaf01763adc2bb8531033a4a8c39285c108ca1b120cec739114e0e4454b40bb808a1d5415782b70e763a5c18d87190632380c2d98e28808b002415782b7057a0da402281d10a9e02ec8b6806d14b209941418147033a15ec52082591d5e0f3c755835b1d661cac13d8ea51d2d0f3e39f87390cee182a1adc7550c9a0d6a12cc369017645b413281d1008a0a0c004854f028e01b452c82af056e0c6c12c435b8e721cec38887431cda1684737428385060dcc1b78fcc85073a8c1b58e9a833b0da405d916d04ca01140e880090a9e49cc092873d0e7e14c40368a59055e0adc39c8147033a0c6c12c8e97114e0c6453f426586d202ec8b6804503a200242a7806d14b21cfc39e87390e76049474f8fc906f23f9c0a38ff50eaa09942bd853124e606745948ff90e863fc2132c369017645b402281d10012153c0368a591d3e3f241bc8fe7028e3fd43aa8a411fea0b0415b873b03f605fc95d42598e760dbc7ec8fa50eaa0c640ca8d12828f15d481940bb83a201141b4825901a600242a7806d04de13ec141872b0e1e296439f873d055e0af4092825312ae051c4c18013037602ec29887630aba15d452083b90b7209947448e8d1d6602f43e4428389361284230848484df0024252849307a2201c1e7426586de3f6432c8d6484b307442a783690012) (ReplayFast.packedGroup 6 0x1cf439c873b024a153c10a853102da196c55f42158a9e0f7c39f87390af60854305833905820adc0fd825886730e943278e4284b33e5432d81e51b69085602287390e76168c2d08e371c721da471a405780d209bc022873f0e7a1ce439d81251f9a09647e8854f00ae3f5430586711fb20f7c0b685310aee168c10a8fe282db2b1c54683391595015e12c8fd100d23f3439f873b00ae19243278c5f1fb1015e0348fcd02da3f641ef816d1fb215a40228343114a20fc1ab80571e8d05b60b68009104a3e0c01c817d1f490d0e12c8fd10a9e011409283430aba15d42bd8fd91f0617247b543438e7e1cf439c873b0a622b1c5468acb157e0ce62d98769158505b612c8fd10a9e01a47e68045024a3bfc1f0833902da20ea19cc0530e7e1cf439d91f306ae0d544168f830aba15b42238fd9245a3f8c31e8a8d0b661c0a0b6c3e10e7e1cf439c873b10ae228420a816d1fb215d42988265958e1db456542598072102c7d242158eaa38e20bac05307c2499a06fccdf111d00e6034803904de0114004873f0e72049406f8fd50aaa184c30581bb02ea3f443248739042a047c5c342158e762e2208fc76f0ed2488410f40df80d200e47e6826f008a002439f873d0e721cec09285d901be3f442b185350cbe16644458215131a348c68a8d1f0bce334c33e825908c248b47f1811f1f050966022800909261ce42508559028611140e58fdc842b037c034834f0725047e9028643063e047c91a85090dba1b7c3ca8d590bba34c206fc03900d209bc02280090e7e1cf439c81250a9e08540ba80df1fc615dc29889a1132217844cd42159f9a1cfc39e898d0a6215d47ec83df1a2d037e2a7806900723f3402280090e7e1cf4092817501be03543278fd90aea37cc29840df824a002402280690072153c0ba8fcd0e761c3c3338d530fd61b5c36a8ea11f05035606a899b04b2353a06ac5b30b46267c298403980d209bc18f804500121cfc39e87390e76049406f803901aa14fc10a854f04ca0e9468a8d2f1322263c69892070a6220ac2ae85a70aea15dc2d18d2d1a56193c2ed903b0da61e52132c2150a9e035429f80df007201a4137804500120494132834308620ce441a87b3241a3a8a1a1c73d0e721cac36242658e7e1cf4249873909421114807835b086e0d8469f89950bc214c42d18d3c842b035406f803900d209bc022800909261ce425082150ab2111413285630686403c21b8d3f1a4e17849354343a5b645dc1e74265a006407c1d284371a4d085606a853f01be00e4034826f063e0114004873f0e7a1ce439d8125042a099480183a51a5e26444c78d31240e34ac2ed85311056193c2ae864320361e54916857d1f22408c36d923484cb085406a806904de002413283a50cbe34aa132c563042a035406f8069008a002439e82af056e1ce439d86611a3e49ac2188437201e1b1423e8330842b03542ec818b80d21a0a06ac0df00d209bc02280090e7e1cf415782b70e721cec09280d5200e1554305864902ea400c2b1926b086210dc80786c50e1e0d0c7d741758e7e1cf439c873b04ca16cc2d185311342269c3b4899e81ab037c034826f008a00240c58215089205d41b38543086e34644ca845501aa405a22ac0090e7e1cf439c8125100e155476f85310b46182a0bac009074e349c21b8175203d11262b184490cda07d2224c0df031608540048367086e2df210ac04500121cf415782b70e721cec2ac86c50e1e1cac224821508aa0d0c7db4455808a002415782b70e721cec40383431d9d11260228009055e0adc39c873b06863eca0c5c0df00d209bc022800909261284222844908aa062c22f8d1508ee34b222fc009008a11540c5847107fe117a238c4711a4211cc68e447188ee11c46a4445f9a6e11dc68b445588ca118c68a8d1d07fe345a0c5c70f008a002439d818b08aa117c68d84711a860ffc699445f8e761b5469284711a9a0ffc69d44559a621b54694418b8ab20114004873f0e721154403860b0c2619240dd845f20463bbc96e818b2075117e39e873b25463b2c3818f910afa45ac80d44558e76405c951806e889310c42b1866924d50f3e2b1865f24c50d9e004902b100e3baa06ac045001203544038eab009a00bc6c1826a86c334bc4c88d270a621a642d38d2c86b71ce43a18d2286a700d41b0434386360a7e18c829f1a1211f46874335a2d6409a06ac54f008a1cfc39c8e811dc600bc305867101aa3b9a0bacfbf0012264439f873d056e0af4092854f0a6215ec2bb827b1f3a40f41338cfa81bf037c0348f27068609bc02280090926128421884450ab20cd479581751e390d0e00483a5074e3cbc4038ec0866b1cac39d8d151a5a34c42328d2925461b5479d41758e7e1ce42b181751d8207d4324865f0c163cba0bac539008a00244038f2f074a4af445d40df80d209bc79380df1e3a002439e82af056e1ce40ba86c50e1e1cac7958669042a3b04403831b0d060c64686417580d23c9c1a7804500121cfc39e82af0e720af40928f3704a6072c0a58013007a14c474483931d8200cc2ba8f3281bf002415784930e720af425085550ab221cc7978f37088a0e946938d2f0d4233c206ec1991d5502ee310861b13320d0c69e406980d205d400487390e76037405d80df0e3a355c6aa876d0ed6352420d8d4e817702ec3df80dd08fa)) (q (ReplayFast.packedGroup 6 0x3f2400080391fe20e94013802f008a14fc903882b0c86153c004873f0e7a049498380130a6215dc2bd8fff1f1206747d54027800a00d401340578e7e1cf42ba853115561ce439d82148073001410e8fc90a9e00041fd826f008a002439f873d0e721cec092880704b205d476a8ff5074e085429885770b460a5c7ff4027800a3a7c00083fb04de0024092802700723aac74d88070aaa09640318e81079a19242af80571d25018e193800107f609bc004873f0e7a0494403855504b20f3429886490aba15fc7738f9900af06040fa4053864e1cfc39e81251faa3f642aa857f0a6100e6013832700020fec13780090e7e0b0439e82b7024a405c7e888070aaa3b7c1e68531074e3e442bf901b03f607945d740278bb200041fd826f00123a9c74d865f074a1efc3418d2a8003001401380011d4e00d610e8e9e8003009c01c8005006a3fb42a78001000a011400481251f561cfc39e873b072201b40a38fff1fea1c643aa864d1536390471f85a10a6100d60138039043a0e140514027806a00e401380051d3e014c7574027804e00147d5819b1f56011400482af056e1ce439d831b0e460a7a028c1870096018a013c0350072000429a8385004e0e142c5804500120adc15e8fbb0336015c09f82791eb23e6467c826900a1015e2c385831f32293481d4035807200d42af80010c9614d402280731d3606642cc888b0c8601c402b8f8280e307940384073808a162c3df92c91116227c01c80350abe000432585c900120b0415b808901ba01cc3148385028503760ef81e504ae3a4a044c0452592223c402888d230600e4000864b00121ce439d802f01ba02220a1c6170c4a4a140fd8ce081bb2e1c5c485e716f6189410c4035800a01147e480352592224c14083331d3d00d600281971f55000600280011f923fc474f8009100e3b5401a80dd1fda011439f873b0332050c9648ff50ce609640aa839f1f1202240c5d2230ae1055633988de828701149a440dd8aaa011439f873d0e76049433b8e9f01ba3e242bd85310fe2243c49389390c363fd206ec73f0e7605fc02585710f52190c12f8c5f1fe9000602280090e7e1cf40928327043a00047e89017100e155476f83cd0a6200d47c8855d0afe406c0f28ea700d305fc025932880030004029c385004f4a140fc4001824a000401383cd0aaa0372013c181067100060348053008a002439f87390002409c3ab816d082e2dda000c0452592223444991830502009c00040cb846a3d52000c04500023aaa013c0450012231c0b68027019501a60028045024a3f547ec8555079a3a747c181891172012c74d4053808a04940298e8b0aaa0f3403240539116190c193873f094a0b0c24d8493024a014c8138555079a2de47cc82252075014e02280090cae014c1c28d1e80a722348c18539064e0114004873f094a1cf4161849b09261ce409280530b062de48a98559028640ac755826b08620e140e540538cae223c40281bb00120b0415b87390e76015c0fd80531f4207946768ceb0ede085a02bc3852509014e02280090e761d541c28d248073001402280090e7e0b04252873d0586126c15b84930e721cec092826f1fce3f34193821d2006014c01c90070aaa182c8a983cd16f215742bf8f8d03f6404c805818103ca4b246768ce111160d743218ce70dbe055201cc0051fce08748018661000a3f9c10e90031f5e00e402b900f00d23f34022859d111a460c0d18f2680af00147f3821d20060c9c7e6873f094a1cf4161849b092604942ac83cd16f214c42ae857f2016192c8098f8d0a723ebc0c287c11d45014e7e680051fce0874801853904de01140048739024a015c76d816d200e0eac1a99183111a062c807855900a60f346978cd51f1a178c1318ea283173f341d58faf0e861ce401c8d2e82db1cfc39c8dd280d31c847d74057801200f40a486c9055e0af443940539f5e00e60cd8ea2800b001401c80691f5e0654751400580ae00e4034826f008a002439f873d0e76049400280530a9e15d429881750c7a1ce439d816d074a08520b6c16d104a3e540bf8eaa82db1ce439d8f0d07c205b20bac73f0e7219c4305405380ae002402983a5074e05d480b88071dbd05d6002805700a60e9c01c80090e7e1cf439c873b050605d4403855504da3aec91681bf07c209920bac05700a60e9406e803880a701a4137834f008a014c12c818b202e199c0ba418b80a601a4137834f008a19a40bac3931c5d014e002805700d209bc02280090c92014c0c588071dbe05d475d8283807200244128283067306647494283830200e2136c1811d9105d629c85630e760f840ba8e45107620fc42b889308221dcc2ca405380d21a0c02b864900a60014022800904da0a0c19c8f09104a3e4219cc44d00710a0e2b185390dc909b6034826f0aaa001401c828304da05fc136803903023a9a136cf910e463dfa029c05307c209b2141c73d0e721cec4108ab70ed22ac2002c039000a0a0c757421595122adc55885b30ed22aba002c06904de015c1a7821507be0014022833904b2405c32a83931c65096639f873914350016034826f00ae0854324825900ae0f7c004880700d209bc39f87390aaa184c0dd800500720d0c1d381971d9d0d0e1ef806904de0d3c02283931c5900160028ede84b301a413780570cf208561ef80450e7e) (ReplayFast.packedGroup 6 0xdec3e2403590960eb2019c033153e103455f403387fe101c555402f8e7613a48b340298a2a147c30740278a761662004c3c501e9001626189ae800300240008911055e0af4002838b1a0100160148005004e400a014c0090002244415782bd071e3402013c0050052009c8074029800a3ebc000855b00121cf415782b70e721cec22186c51d46034c23e819b0661009e000800912220abc15e869504a5001601380011d0e156c19280090e7e1294161849b056e124c15e8125000a3a7c74b821d079a2de42bf8ea71d2609ec75b826702b5001601380090002059c0dd8e870ab60c94022873f0e7a00142bd8587245a16143df8fed1f563fd43368fff0e36037c8ea4005804e0024000816703763a1c00281eb1fda3eac7c48575032a012c40a8ff4800b009c00280011d0e157402280090b161efc017880700663b547d58f89005219b4034804b212e07947ff857d1fe900ce00280011d0e157400481670376156c0208325008a1cfc25282c30936124c0928b790afe19b474c80331f76018c7bf403380663e8438d93490be500ce0259097019240ea017c0090002059c0dd8e871fe23edc7ca857f06fe012c0649026804f00bc1fd873f00020c9439e855b004e48b474385850af61cec34080332036408c32d80468067002400081670376011439c873b0cda06646a9811f1aa100be1fd873f00020c9439e855b004e48b474385850af63a9c7578eb70cda0f7c340873b0071009e0008e870ab600bc0138ec30cb63a9c2ba8eae804f00bc324800500023a1c02280090cda196c019901b204e3e640138577100e00d481d8029026638c4203838f08e2034a019c0011d0e157402280090e7615d480b8f91100e3b7c014926d00d100be02280011d0e00bc019804d000a157400481670e7601442ba857d202e3e44811880702fe3a6403380691c621ea40ef8643240a02dc91a85090c061b7c8b681f108ee355a028c005001201447ca8f99100e071c7644051800a0004743855b0012059c022873f0e7a04940bf916b204e406c4038577006a40ec0148e3101aa45b43018d1e80670b0415b8e931d4e15d40fd8eaf07be07946d385a31b6900be022802f00663a4c757818122d500ce2c5834f00023a1c2c480050012011439d804d0f7e00cc0288067005200d4403833480a31ea47398eac806b45ac7734033800a00247ca8f99100e00cc764402f8b1600140008e87001201142be802f009a1efc01a8f951f42201c74c80670502224c2ce871b1efd00d62c587bf000a014402280350ae10146004802b1d32201c797403580023a1c2be800902ce06ec02287a90f5a0a043219205100a224c91a8509043e167414686d91f8500be0008e870afa01147498eb700b2425c74b400587f60004743855b001204942ec8005006a3a9c32f8051005e3a7a028cea705820adc1e6857f1d2619f475781fb030205c2017c001008a3a1c00280351d4e197c2ae834f00a23a4c01781810afa3adc4388e8c80a300d40028ea70cbe00042ec83fb1d0e156c192873f0e7a1cec91685850cfa3abc75b804787be00e63aa8e50806b00040028e870aba011410e85750af6199c017ce9f1d5e3a4c2e483df03ca48e48f9402782fe3e62002c02f0cbe00040048027071e1efc0028b82805f00040028e87006a1604013838f1f22199c0bf802e800b000401385d9000a11dc8f781f0800b000401380050012244425282c3055e126c249873900720cf411440398002200401340358002009c1fd838f0bb219f433387bf005f00245c14027855e00040698443001207444884005800211b423380d2800300d4000805f0b0e40c49424001800a00d410e802700020114017865f0a6a00e47c1804b00a222f40ef8e911fb100e60008005008a009c01a821d005e11648c1888d03320192017cfd11f2200bc29f83a50316481a002c035043a009c0008045000a3f5480b802f0a7200e47ca81870aca19b47584039800a049439e873f006a0c9c02990270afe14c42ac902b004e3f5401780450012209401c8f0d008e019c3d5918303463cba029c0051faa00d410e90170a720c7400083fb008a002439c873b024a185c32a855f00a63e541e68559205600e433e92631a3e354c6a8888d232a34d423280ba80a700147ea8035043a405c29c8027008a03e2002c057006a0874193802700020fec137804500121cf409288070aaa09640b69153079a15fc00283a71dbe3b9c764853901f1001609280350aaa0f3410e8027000a01147e880531d3a3e0c0c4804b1171015e01a800107f609bc00482c1056e049402b8fd500a6155430b83cd007207ec7c181e519c5015e01a821d064e009c00083fb04de011439e8125005e015c80b855504b205b48a983cd0aba15fc7c8901b00c707940344057804e00bc01a800107f609bc022853923fa20d48c187b3111a00e402b825900c619246b540578072032c0134039806a0874193802700020fec137873d024a06640bf90171f2209640b6858722a500d6013800107f609bc002804500123f2401a8fed072600e47f888071daa0e9c0cc8d14807300147e480351fda00041fd8027072609bc0228009074a34540cd8faa806b009c0028fc9005e00041fd826f008a04942a780391fe214fc1d29207105e226c01a81bb00e23fd4331805680e3193c95c4035800a))) (q (q (ReplayFast.packedGroup 6 0xb74089831b00e60c1c0b8405380b200c42ec80530cf201a40b640538bb200c433f85d900b2148c28d80530b761cac733416d93762a242f28a9080b314a428d816d0c1e016408c818705ba12248cc8174830f24840c3804682db04642418921004605b20bac119124204340b8c1710312068a039c0310a52146c33f919905ba184a02cc11902ea2482022c37106fa41c2020c8f1014a2372018c04512420454022892100620ca419280590832130402083d10c06230a02fc05f14fe2a143b48a7880b301cc022892100b213e427b916704330adc10bc2af063501ce039890083072adc54d83fd159505fe869817f20a101ce02289210062185c10b8219127218dc0c1890911e2243c03988dd072a1f7405284e507e9086602289211212243c1fe847f1205085e02289210eea0856240892c83ff097440441b989f63b5c76d84f909ee459a022c04503721dec48041b9808a015c4e181b883f30764159831a83d30b5c96241b98062008c29485230c8d04c60988a850ee629e2098c77b0f1a2c8a076c9a70eda2682028c76d00a22b8202bc76d126501160188023127100c602281310fe2004c01080ed00ae06e404980308373130c0fa82ad230903b60f481b90fe101163f881310a52146c30680ed03f200cc02284e9124107e63f881e903f2015c064892083f304c4294851b0c1e07fc0fc892083ff07a406440ed8a52146c076860e83d31fc408981311372230c0f480318e7613a427c85290a361834194832522ce0f5c018805380a62c444ed85e5156107e627d811e83d324840c3c03303f2061c58841318262044c0f441f98f061dfc58541e98fe204c402b81b882b7137427a4131826214a43f885230c820084009809503d2056a0fac4c3005d07a60d783130a52146c16c81d9170a182a0adc9271202056c3c2893282b71fc40ad84c30373248401980c882b7240449387f102b6248427480450f1624b20adc7f102b647120cac0af0f0624ca098c927015e1fc409889210066061e3c18789163904c61948325098200bc00184fb0261060e27c815a82f30b4c0e480f082671794121411f8a52146c194832511860f441e980ed899a1832064c0c914ea1e2453c40c98f1e1e34585409185ae0c6a046c927080e243a025ce711279011639d9167056a0ab43a687270e9500ce241802309e6108c022815b009604340468033120213343c38932811b240c034c327064a047c897836d00cf0dd4839404b8e5243c2022c46f12360114010801b0162120c01184f3084623744878023124e1e0c203848312060c9c1a890ab014a240449989c311e10116011878f124d008e033846f032a246c0258067062e13cc08d8023090604cc0fa402389e6012c18b811b026607a4033813308f6012c010801b01621c3c39d85230a360c9c296832508060d44022818700d2008c36780c901521d848cd82b1077203b439586cd046602340b98179030643bc048911883070c9c192910320b60dec8844179864e0c94896908106f64512076c72d0b6a2dba064c70f0a46146c00d80130e521c9c3ad8179233605bc06481a905720aac0764179864e0c940bc912b21664314881910f10ce44a20bcc3270372450c85b9119219a442483e84370482060c0bc41b9864e0c94048837b209240fc82d886720fd047e1938325224e00e489d40238e76061c03381330a46006c31b802323361d6408f404586d213cc1938325083a449c3c38044823f18dc033847b01c2012c39d85290a3614b4010818700d21d740dc81f90e5a1b34170811f058907e619483250cea19c46dc411f8e5a09340d288510f0e2682011c47b0a36008c00d80130a5a008418786f104fe028c13e887f055216d4396811f0d9907d63c38a9683e313d40f5c84b10f907a63c38ac6838f0d441f84067838e04cc033804a83a30c4c06441cb85ce051c3008c7f1a8d071e025831709e6065408d415b81c6056a0dfc315040106660ce91d8832f0c2406482ab0fdd065600d802109de0c5408189f28313136426e896a80970654480804b137224ca025c1890612080448d804b11c6065c258890f09b20d4423d8199021a46640d1c073033b1f5c27a4199922e1d0428d8327002614b416c82d7029a23a447b86cd025e1a84875404b8b6a012c0d4419582ea24040ca890f0806065e2418902832b37dc0c5c93303131dfc496418781c2133c8b34181861e1bc495292c482eb24241ff890e82e312cc257894282db24b40b3c773127101be36b806e82b71cec41941558bfe12220a3c2e70c021d220a1c2e7217d04fe05781e882670ba408fc4890a82180417484d10026008444c40f9927a218421e40df81223824834406986520c94301806881bb10041d940d58992032e30092e6819318dc0ff40bb8612080205bc4cd08b5028e11385ca812338341ba837b221d022611182890db23242039c8dd121e476447840718bce090a034c4cf01220f5a033c78d0f0e2c72032c777124d018e4a887751295017e02f8b230f022ca202fc76f0eea2c7202cc01b00264914027405781c21314017405380a62aac2f389d280a717842f189c080a328f44a880c301dd013616b87ee8097146c0098a150fde0b5c0a640478a52148c28d852d008e104c3da8afe808f011c3bb876d1621011e58b87831651011656d832f1561010626093348073) (ReplayFast.packedGroup 6 0x24bc472827101f6244a00fc003060a23b2008c625014a456a002c011125e000c18489350eda0014240891c80231a5400281650022007c00182a70e96133404d8271060a0c0c184830705da23940a28a3914be25fc50c8ab3129e2b74166822301b606ac6c2808301861f2c75f87c6828b23d439982cd028a25944b6896112b224ec6c28223035621320a2c2cd0e66036c0bb894513fa292455081ab028905de06d82cd0e6604940bb89e7148a25040d58d850106030c3e58239212105de06d82cd0e66049411180fb127e27dc49e80c301061f2c0de909081f7088c06d82cd0e6606ac3e387cb127a2352002c0fb000624a434a800506120a9c0bb874b09921dcc51c869d15b905de34a8a2f0d3a26fc56740fb80060c141818309060e0bb414182c301f62c9458c8a3712f6296c50887330446036c57a88110ee6096415e846315d503ee1848303060a0c1c07d869b02ed03ee10b80db05321cc4161852f0a4a1c14176812714662c7c506822315ea1f640be82bd08c62b9c06786df01f6078c860429994aa1a6c50e421792ee1a6c4ae417f882e0f0a0bec77f0eda2c7a0bbc7691471024e4ee876d1395013e3b689968007085c00140198ed22672001c01102520064095801f01260b7414c82c50006013c2ec91e30135024e0bb82bf11ca067c16d8011003e23840e48093024e04940e2817f02fa424a15fc12902560afc16242c385862c6451b869d15b10b0e1928a290d3228ca0bbc2c3024a049c428852b0a3a04a40bb860d0ce207ec472820511d90c9634d86a115a90b0e47082c3125e046448e877f12510b0e49789f50b6a120448e878312450afe0088019003e0384049804e857b2bdc517869b15f5018616c80110252049400f80611bb90ade20d83d8855f004400f8093015e23ca14fc5b513e90a66070873905d245c214bc23d2382475a141c9d513621a6c4ec428189d24bca13dc6ed0dce02344c24279850a3252137c5ef04de46842468499230a0aac2eb426f854e0acc8c284910bad09b60a491ce84d71bf410c4265850a300a131c40121a1097e31b876684bb09746058407180909762078403185102566248c4d0dae2f9200ac0150016025212cc0cf05121b6417c888084af1cc425b87fa849b0d441fb4235836e0e6a114c6ed0c763992112c1b90e99087e37e86f9008103d617484d101e9087619783ac843313ac3af421585c61d2a0fcc4e909861d340dc91a083eb39548ec40f98972030c07c41e58e96123424a874d22e202820eec1dd03ca34343c18d1083cb1e3c3c38d5083bb0fac6a541cb85ce17ac66691850bee01020dcc57d230a173c02f41b18de2048a0d1c05d235d06562e7857f0081062e1cc898505520a9c8ee87610c6602320c4c42509ae114a0c3c4dd1afa13d20c1c709199e1c0a0bac03f078a0d342ab875080f7174403d839c8027004c6bd4171802634e20b7c0130d5502ce00980b282db004c4c9416780260e82055c0130155055e00983e48297004c15f408b8026022a0a4c013072d050600991568143004c050413f8026208203ac01300e904c60099152823f004c14c40ed80260cea064c01302ad02c60099340811b004c996407780264d0a039c0130d6101b6009923e80d3004c9164065802647aa031c013076d017e00991e08083004c298402580260092019c4eb0dde1d7a017c013033e1eea013c563004d008e00981d903aa01dc8d340218c22154c1e8401b802628041d04013802624840118013124200cc00d4013805e004c240804080270854240847f0036004c010805f00ca04543c58063162e449409f809b13c22adc04181830371019610a8775003500ce3bd893880632174424401b80362402017c4f909ee00ba011c01b004500be0188441005d008e019802280bf00c428281f480a313a43af40238192008c0984047861e4682020c05f003700c400d804100ae24e2020c11912420144032401b80a20464010801b0162243c018804724920104490808d124e23c430f90ad032a108202bc4ef23d1014e8aa81e52219014602382d90042014408986011bee014c0e5814103f1014e0288df7008e180401887e902260b6428d80130e6e16d40a581b080a30464490802300ad011e0238119124224b40288789124d01460118166808f011c08c89210066019449c40478232044c023816d00a5011e023811900a60fec08989210066004c28d80690292148c00d816f08f611bc24180ed1bae01cc42884f524e621ec12a87cd00a224ca023c11900a6044c086806904320c0c96282a903ba09f400d88c3009e248401980470062146c2789167023e105c1e3806d0cf5047e23d84d280d3044c034407389b6135c577406980e60464291801b023e0c24181919b00d205c44e2804682e304640c5892080d3006c2918073023e0c0c8cd811912420c24029817100d204fc3fa841c82e304640298483084605b6241813f0839047e5c2811f02322484019851b00260c6c16b814d24a6011a08fc11912420c6c16e818a80e70c14018801b00424664155810d114501a60348b0b0eee2c8a034c78900e50166184876080a7014c02c806880e71dcc58b40698226047a02cc053023224840118df700af015c49c40538232248402c8de900a601a4193913d064a44c402c908506de240a034c119124214a428d86130c1e)) (q (ReplayFast.packedGroup 6 0xe14199831d06460c845818adf162a00d621c840d006a217a003c6a90aa21c3c287831d000e142c18f86ef040200cc189816700ea02e4896910322521b8445b910f0ff2099c0c2889487170e7c199831d06460c8424492ff02ca01942ec83850d2a0e4421c885f10960eb41c58ae306fe2c0a1c8cacd06fe2b7a1c5c40907fe2aec1bf846b15310dfe319803286b70c7c190840707e107c646b8333123e0dfc26b835b063a0c8448384af071607c407a438b87fe24321c2c333070a2b4425a8aa6870b12b42578aa286ff0dfc1adc3831262044c1ad43838666247a1bfc333123e044c47f81550f1e24921aac3550f1e1e34584436d8d2a36221b4c31f06421e9c1f843678a822c221b0c7870ef62c9a1aec9310eda24da1adc78711fd05de264817686af2c543c48b2086ab29dc3c48a7286a7101c533417585d213440ba80f483e301fc0f883ae869b0ccc4b983ff12d10d1e43186d108a10cce08c833280630c74191832100610cce19988fe867b0c8c18f833c806312d41d7803108750cee17e8306866b04344c042eb89c60baa01fc03f0c890cce1998937066a0cec89284e925e623bc10388e686870bc4179895a8677120419d433d83f20e8a19ac33512490cee495878112610ce61a383450016381219bc3451afe155c21743338eea0cca19ac78b066712044954307814a0c1a198c54112e90ca634e80f8864f212c1da432590b210e2183c31f064213941f9810086070c8c18f82eb819e114c43487e106c50b0e18781288507423c411425985c61adc2fe41cf8706073c3c3878d0ef639ba0e7c38304b2389c3b98e2a8027034400940ab8156041204bc1cf012d09b660f83ff185909663b6877f1c5109265fe877f17fd08e65fc8c4b043f1e046244217844e189a101c1af011a14f448241f986420c8c3fd41cb9106377c72986a11cc503062d4813722b20a0c06081b30d5a00920dcc6010cfd065618482dd099a06520cfc2b10405000e00182c28317000c0c541958006085a0bbc003047105c6001824882df000c12c416d800609b20b3c00303290526001821e8283000c0dc41318006072a094c00303f1008e00180228037000c00d40138006004a092c00302e1047e001816e8167000c05940ed800605b2068c00302cd02ae00180aa8117000c04540c980060522058c0030281028600180a08127000c098408d8006047a03bc00301d901ce00180c880cb000c058406380060232030c00300ed017e001807280a7000c032404f8006018a020c00300bd009600180408033000c0124005866e1d2a001c00502ee000c4914005800a024c47e4003800a0494001819f11fa08444724005800a000c16c819f1bba176406881290232044c03082ea800b001400c88fc800b067c47e820b000a0c0c501400580a6013c002419f833e2382181c7871421001648e83030f0e0012181ca7b0f1e2c32175c2eb1239014e029888685d70bac592877716190bae3c1876d16250a7608382ea8033045400c41d385be333a037c31103a5014e029806f150104ee09d829c85b71dec62c42c385ba05b2013c375004d0b06375822f04f90a7e1748dfe84f7152c2a4842e831709ec35a818a803f007c14f417f898e05fa07dc2f901f500e61bb803884bf0c4c12f42bf899a397215ec54b10d9052e159814a80f70efc03d424585a60912157c2e10ae50a7e07185668533152454542838a9235720a5c2c102950966275821f0e990926275823985ba0c2410b4225845e1a4a10bc22523d104ae25884b318ca04ac6aa878d02263442095c4b1095a11ec69f412585ce0492094c12902561cec18482c483a71ce454341bd86260b120bec69504c905de3c7878b123a12044944127850a088c12441258c023772027c1270252013a049c09302260aba049c129024a0b740e98002809f0c4c049401988d20064240878112510066575804f0032120423a8a3705862b640a2c42501f100660a282df003105160a289d90426081c5868281142105162408145164a1e0458f41458eea1dbc58c404f809e25343c38481128d007e071801e81f7033c40d409b899a27c2049c63703f501be3b68a7a80a71e1c3bd8b24809f25243c0894c803f1cec18a9170800b1e0c5384003800a000c153801982560494127400580060c141818053000a26d44f38205131500160298003060a0c24002806f13b9001628e852f003e1d0402786c700060c2418185250e0a014c0028305024a00644d589e3141a261c09786d721f1006628e852f0e821b1c00c812702a2443410286d713a9013e00f800306121204049805300060c14184804f00df286410289a4809f007c2408003060a05dc102848100a6013c00f405380060c141818053136a279c037829f0412293a037c0030606014c1848a5f003e1da452a405380de007c029829f0ed224a2037c003060a0c2404d4053803e1d040028003060a0c0c184852b0a4a1474297863f01f61c14363805313ba28641048b1280a714ac28e87410c1a014c4d58a09141a178c0374053824e014c36b89d504122c1a07dc01f00060c2424080fb028905de3b68a02828b2c043c18b1281f714ac292851d0a5e1db43b58412803f000c18388d900060c14184801f0137277450c8205033e269200fc01f023224a43b9891c803f007c0018303022623d447c800305da) (q (ReplayFast.packedGroup 6 0x25f413883a712de07c44af425995760c0c4b4417b800e0e0c25980d906460c8424587e102f602ec100896314ce0c4c14f417b800e03641c184b306420c8c24587e112320d8c46d405d8ea61c3c0df90f10206022c376805b0e5201740bd891903f3001c06c8383096643c4368833c82f70c742858503063e1cc43c888d1111e3f1c7f5855b0b2e3e1c0bd8f6680bb465c02e808682cf00841658a7301762b940b386d1024204344ba41218706135c191831f0241059e1c182cb14e602ec57284d7004243c4181897480430b2c003838309660364191832104b21cc43a082d511f61bc443a85470d9e496424c84d50c2e202424581f90f961f8442780f100fe0db45398975157a47640b383ff14160fec55491a30a0e00848b9436d90ea135424c84970de24964367830f0c6618bc003838309660b5419083230e62036440487cb01e222fc43c885906da089434a874507520b0401243a98bb21a5403f8007070612cc18e83230aae0f5c27a843907522a8a112c72d0b560894012436d823e1cb42d5842b0049096612c8a3f14ba294413883a7149607c450f4259863e0c8437888750a8e1b3c26a861706da09645878ac50152284c1c2d1d9014a0e1212cc6f124b2001c1918259074a29cc51889af04e21a5407c8ad2874b1bc443a84970746496436786330c5e018c4d48024874708bc8bd436d92c631844be42cb88de0b2a1b0c20106260a9c0df83a70a8207c41c18a2712be279451183ff060d0b2e1c18787000e12cc165836115da135c1d18a5d060625f41b6809c8747001c1c184b30d9e0db62418ac50c2e2a542018368859711ec1c1878f0ef6001c191831f05962b945698b1509ae07c4518845b01ae09642668a5115520c0c4ba90f1013a1b442e784510142219466687cd03822742165c47b07061dec1d182cb074e0e0c1a384d706da07c44d98143199a1234045887512be0c0c50f436d8706135c4e38143199a1234045887512de0c0c5254347959a07c451642cb874e0b2c1d28a2d074e0d1c1b680a9040e27921b6c007070612cc18e8323063e1b4437386ed08a2018c432836d085d0d1e1c184d7000e0c8c18f848d099a21d45118a1f03820c0c3e5834712bd0e9e39c845b01ae0b8c35b848f091a17e42f781e501420ac4349875f0c66018a1d2c007159a0e9451587cb08b607042668aa285970b2c0f88acc8597001c165838309ae001c25981f1074a1f2c43c80f1038213d403f8aa307f615044d685ff054e0aac28385f101421d321d2c38306460c7c8ae886308a21b4487880a912de27fc8ec8ab883e30e0c003893d01861f3c42e81f08747001c1918adf074e277c1d18ab5099a17fc22d83a5085d0e9e0038323028e1cdc1d2c69501f228ea1d1c007070612cc18e8321010607043e887cf109621741da81f10bb2030c06b8a3a864f277c04181c1064e1f421a3c34721e10e8637986e900490e76014845c8737088c1448cf4872318bc1374385a34a0fe2090c0cf06c6479422b40098ef60022019c2e9024200cc07a4343862a080455d429fa3b227aa141c7730eee2c220f8c31d064612b421d40098eee29ca003c0070012235c0f882830ee6044c535846f14ed0a0e004877b000d002600388d70666044c537800905060ccc0898a6f05d20a7a141c333022629bc083897309ce036c399831d06460c84568876f15fa1de40b28af30d2a05541c28282853f0ccc3ba839915f100ce1e2829e80131dbc57e400791ae07c41998007001200cc57e8ae316060ccc268817114de2be41a1878b15e50d0e19984d102e229bc275856b25e627341038a048067235c003800900660e4458d8b2109a20ba40b884eb14ee0d0c56b84ad09da25e426e878f16120d9c55684890bde17e40a4875f1582185c0c243438686235a1cbc0d1141e2b04203833a872300cc46b800700120e4449b89310687132c0b8834306a90e4649b88d7000e0024498803309d61e3400388d7063a0c8c268816502e213b434a835514d2258c97984ad087227ac42c915d23b2299a1a1c48902ca17bc029826b8c6609aa019c1f11231002600487870efe044c53b400986662be4089878114dd001e46b81f10666001c0048343071600cc57180bb14dd00ce48c84b10e620c8c18f832109d61bbc05d878314e64bcc01990f114ce27ac30b896309b2029406d881f07f10e2e57680bb14f90d0e1c58aed06860e4458743438dde13ac1998afd063e0c84979803321e22b1450983430c2e25f426c80a507f24694080439186661e3c57e438b86661e1c48f426789b206161ff836882eb2af40b3c31f064200d626c83f0801307c446b8007164e0ccc58181130f0e2a0a003c93705d200241998035000e2b8c55285410309001e0b2848905d20e64003846b024100d6174839900120ccc1c88175006a12b41c28ae3071629ba01ac2e907320e440b2869506660c74191843910b2463401a80330176059c30b8a6f09b20d6a01ac1650d2a0c8c18e82e907320e4421c885b10f613b41998ae304ce00d20bac00902ea2b940aa8aa482eb0ba41cc81650912001c05d81750a8229ca1c8caa3159a29a41c5c4eb0329099e203891902cf02ec533403582b625c2004c2e909a20ccc18e832306420e7c1c5848902ca0e642ec869500120e140b3800715c62b3401a8ae4830b1e3c5724167873e) (ReplayFast.packedGroup 6 0xb7439c803101660014034827e81670ae413e40738706137418180210612015c09282dd0e7200c400480070966036419e88fb01661d6406486fb028205dc03985d5092a186473340b3863a0c7c7f08ffd0afe0e041af4057806200840048383016604cc0f3830900ae01640b7816d0da2056c3c4897515ca0484528415b92f22ba40908a568267049401080090706001c6fb813323d2123406592e70bb2056c5568ac10486275a0adc02102660164059812505ba47a424680410b0615dc97385d901961b4426a8031061205bc6fb8007070612cc06c831f02b60cf47f587231f51056e1c1800713922a941218aba826700840928df7000e0e0c259831d064607c43b98ab50266399c973869509922b7c21c810d10b619fc4c0887b07f6056a0f8c009000e0e0c25980d906460c84590873309b6017440487d510b200840928df700122ab4003838309660c7419181758382275c065814709921a5421c8ad68267001c1c184b3063a0c842ec8601064d02ce092802100120e0c003817503ce47a402c848d09d6222497380b30bb217d40f88789155a2b0409989d683e30e0c0038aa9157a090c4e841e783ce00241ab838283cf0024141838282eb147c293812500420e0c6fb806304de399c9738695092213242eb81b302ea136c0048007070612cc06c831d06460c840ba87330ee620241928ad682eb001c1c184b3063a0c8c55a8adf13be10e443081c0824b24c4010812506120e0c12c8217006200243bf81e70c2e18bc31b816f141e059c0ba41e787061dfc3988125042e13640108009000e12cc06c91e900b213ac368833d15d105d60928383042e136400487310efe2ba40fc897882cf0e0c26c831f06420e12092c0090706049458d8773164d049600483830efe1db4590403585ba0492018c009000e0e0c25980d906460c840f38031006a085c26c816716361cc494d41678706085c26c800709660c8c18f87730efe2c9c0b3897d067613d4509887901524bcc43186d109d61144576416787061dfc3b98b2709b2001c259809d0c2e0da201ac03103ce145c28a8021000e0e0c25982dd0bf2059c09292e70d2a017c24681750ee600d456f91e91572185c0bdc4d906d100d61c187730042001c259831d06460c7c190843910b246340f88a3b23d2289c30b803482eb00240bd8ad68063145c28a80210012096416e812502ea2b5c0188e6704b7017c0bdc1f1146900c628b82590a2a008416e8125001205d456b81e7000e181c2aa86050aa2275c55680830062030c12a8a3482eb096401081e7000e0e0c259831d06421dcc3c48b1502f6096c4d78e67091a17648f483ad0c2e21148c6817484b7145c12c851500420b7409283830f122b4c02f81f1146109661c182590efe1e24587425980120e0c58d87831611079e0f3890c842f2b1400483830efe2b020f3c383080e0ffc0bd81e7042e1dfc4984217801224aa0f3c5170a2a0084003832305ba37dc0b381250d2a017c55180f9144505ee010800907062c24554877f161e0b7426686052309059e2fc8e66804300241c183550042059c53b87730efe2a0c53e8a6709b2079c8d0809d0ec209bc27589630da229ac0bd812107f60ffc51f8a650192214c04d41e782ce00241c1835514ee1dcc5418a670efe29f400386330c5e079c264805302fe050c04d85d9136e090c53241e780120e0c1aa816714ee185c533877f14fa29a41c184d9000e12cc0f8836914420ffc171854114c905fe2648053085d059e1c180090f1a00843bd8b211582136400384b302ce0da430b91a10ec213ac368817b15d1059e00483830f1a00841aa877b16422b043c38b1b000e0c8c1ff8403155a2a4c2a0809b0bfe0aac17186950be228d407c8ad702fe014c24c863323410086004838306aa192415388ff0f1a1e1c3bd8b1b16420d9c18a8313155a25e4507802107fe2b02010c00907061e3419d8ac0801300241c1802106b9002601080090faa24dc02ec007070612cc06c832306421ccc26d848a80130024138891500120084003838309660c74190893d00ba28ec06b845b0bb2133455a81c113be180458a840d075a211c43d8007070612cc27a84dd066901761c18777124a00246fb8007070612cc190832309b60364399880910b20c7421c8695028e241c00381c111cd002601082cb000e0e0c25980d906460c84541873309b61db4004880914fa1f2c2378a6b02ce29a402e833d0dbe28fa0b3c007099239840a18a65038226da02ec007070612cc190832301b2202442c87cb063a24f421c8a210d2a085a010c2cb0042017405d820102ce0bb418981e713d60c1c533405d870600843c182cb053e0c2402e838b04e20d1c22d80d70d6e0fbc24680730aaa095202ec2cb00420e0c3c1829f070601742068407158a09c454e8ab9099a07c422d8a2680bb0a7c12d805d000e0e0c259817b09ea1b4443c80591cee463430b8497091a0d6c12c8ac5148e0e8c97389af00ea09fa14fc25b000e03a4199811a84b7017487886d1021a29ac0bd81e786a60e0a0bdc007070612cc191831f03ce114202ec05d0705059e05d81bf12c5008616583830042017626b84dd09b20d0c4b180bb12e100860b3802104b60b2c02e817b053e0a8439882cb088e02ec1c5818b06c229a214fc2cb0042059c12d805d02f61cc448c830312c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c5d5811117e5029e057878f0ef6306c62984eb037e4bf43778b65177230a41378395014a029a183c30706232fec3c18bfe860f1e3c3c38c5086070c0c3c6878f0f0e39a2181c3030f121e0c71343039c421dfc71142f585ea1dcc3bb8e2085eb38943c48e2885e313ac97942db828e0e44135805e85a70bbc1788ba88597017461540cd85be0332164cbdb08122f7215bcc2107fe30ba151c4b1096631f214fc4b3095a31ea037c1af00dd0a2e49e8b4684972f2c1258c36850730ec3bb8c3484df09bc20383ff183509be614840d1825099e26e84d916b9098e5d591d917e506f639d81af037907c613181f116e1098e148828b178108ae131822b24d1098e290852724d1096e09b915884b330541ff8c2284a31364617424b98aa1a845e9423b865e3042118c4b1095a30e2033d12f0072019c89340ab862202aa115c2310a0108865a28789168d087631b83ec8437086c62a878918a1086e3c1877f189d085e5b3878916c9080e1018c570efe3162101c76d0ee631520fec1fd18b21e0c62941fd8eda1ddc62841f983f21e1c16d41f998021db45ff41f1850a2dca03dc07b095107ae06480a880b3028431980588053134401441e785ce0e620f0c2e70c02051c66686a90405076e31b826f25e6123405486ed0dce060c03189a8839b33340504185895e0cbc27a81eb0761060e0508e6482af15640ed402982620c4c17480e10e72171c0c1816509121aa4359802901a2055c3678231003a03d20c1c2e902ca26b407686a9030504c666681310bd6060e06886ed1cc905f60be878f0ef6396a0bece110eee385a0a9ce110f1a395a049c1530c6e0c4c2da83870ec21b9c049415f82be271209cc5b5027105ee16780f082f316b49a54175868201fc24f41678546022a094c4dd0251056e26c8e0a8267322c1158c8c825b05ac29085150d9a20a2094c4d9198500160028798824b12dc3508af0822f044470540b38f061e1c7084073844635a2034c3cb0305013e2808105002e08c201ac4d1019500c60188035009e30fc14080691769013e0398c41006a00c43be878b1886013c5fb406981662e6c0348073188200c43c0878b1886449461f40b3806202cc5a08117024902ce0928073188200c401a804f188630940948bcd0d3602cc25f91d90fb21f34460817915e104a6026803482431f643ed879d10260782088c4e50241042e173812880e712040184035988a01cc6218031006a449461f8779022100d6622807318861ccc0188b9b006a2fdc3ba82f50ef2310461f8e79179a042c5a08125176a04b45f18285044609142398c30825b2e6c59c821116fd04961038bf6821731140398c4300622e6c01a8bf70eea310473c8bcd0ef230fc17a87330216059424492ff00ca05545b086950aa217642f78c310b42305c06d8207176a18d40928be3050a088c0968133072a3092099c4b500621a0415b83fb043a301a096c2c9108a21243e3880d043504963bc8c3f0c6a1dd462085a1006201dc0b4858903fa0adc0d1411182322fda059c11116c101ce3b7806997ee00d608c8031987a00c46218035188a01a45a080b300e62fdc3c6878f188230fc0c583a7074a051c6188bcd02fa2f8a090c61f014a47648d28262816701a401a8c45187a2e6c0398bf70f1e30fc1038545176901ce0188c4305ba00d43f78c4480d300c46218c3d00e62e6c2b58c3f0f1e01a2039c031188612240b28551006a311461e811317ee1e343c78c41187e17bc05080a9040e2ed201acc3d0ef62fdc0868073168200c46218c3d0ef62fdc3b98c4104e230c416e8777187e02cc5cd87370c02051c5e68c6106361a54167803501862f8c15987cf04460754406824a81672d8418080731682036461e877b17ee00c46218777187e37dc60b82dd0ee6310439982d3010607043e587d10ffa02cc8cc8bb4816706ac3e3822101662f341118c6117c502ce16e80d70d6e1764128812d039901ce61e877b00d3044c5fb405d89b60ffc1ca91d9014a189485d4031987a1db43c38c4517ee00c450a8b9a806330f43c38bf7021a30f43b68c450f0e2fdc3bf8c410f0630fc0898b410062305c2588b6100d22ed417e805c80d30c2431b80a90d9e0c6c37686e70556018429e83dc80bb2d8416a80d9184a0c2439891d903561f643ce87cd11820c6c3f282d7179a015e11d81790e8900d630080cb091213245a0893d186100c62f3824318490086275842909921ce421791850d7e0a9c156816f0ba64682004c5570689001e2d08062800b001c1c184b306420c8c004800500622c8426d80d90e66202442c805d0faa008409281e71bee2ab418e81748063001402b86170042049416e8009000e0e0c259803106ce2ab41338ac080630084184800500ae04940188009070601a44bc84dd072e1484293803502de2b5c574825b060626bc52b80c924b100161c1877300ae185c0928021000e12cc00281e71bee2ad41338ac8800b0014034c10d00410016002802107061e2402b8617024a0b7400384b30662259c4b4834d02f50016010830907061e2402b8617006200140b7862f0c722af40b38a0a800b0e0c26e878900ae185c0928021000e12cc0028ae51bee2a940c28aba800b0e0c26e878900ae185c18180730da200145288a470c6e059c4f4400580ae049401083090e9a123497385cf093a) (ReplayFast.packedGroup 6 0x1894226876517e2120c5ec81c717dd115e36a8c7688ab1b5436f8be888a70e54991444d85c613342a0845b06b91116266847b135a027487880a10b9a1e7a21bc77b1b850e763c38dc083cb0b8c18a86b703ca1d2404e87b107390c7621b831d067b1e345e9431d886e0c5c279833d05c61a143c68445063a02742768b47183a0fc41c88633174230ac02f868d0485094626d8250888b1ec42a082f4867b0cf421bc437088a1134229878f17a1114e21b8445089a0fd4228c77b17ad113639b842d07a111163c78437088a2ee45d383a708931dec5df4445886e11145e88b8d0892041c599444989661dec5eb81bf05f600c45e48bc709ae0ec61d881c0888b11141038b9e888b0c5c1d38207079911062aa84fe8877101c6164437886e1e1c5de4437886e0c5c1838433062e059c0fc44378f0e2f52219c787040e2e8a216c31503c9039631b80e483f70c2c31b8a01029607ea15ec2bd249e154433d442ba5a220dc33d4429844605441b180cf11090e862be80248283125424e81410a0907660eb81d90ab20acc66b438b819e096a17dc4cd0bfe10bc3548541054e26b41c880a1107200920bfc39121e202742be817e80c717bc2fc806307420f8a064c3910822032213bc0cf04ee0d8a126c405049903b618989ad05f603b4154838b01a208d4012438b8d52477217dc51f0c76060a0a0c1410e9900f617484d1259600f20e3c2fb119a071a16cd32b1bb109ae1c880a925e6123402040c9872205fc02985f90192018a0a4c26b0291049e1c8838b24b21bfc16c40f3824e45e4079412781861a7409341cd85ce079435b87e682630c4c098848d25e21d3431c81cc827f04fc13f439790ea1bc43678497091a18ec31c8397004a1acc66d842e88371ae40e040c981924baa1fec7b9083616f2194c42506510f1617183c487bb18dc05486ed07b9071e26f839507fa071a1fcc3f906c503e635080f883eb13941fe81f48247032409144239afe46fc341441d8dbe09e205fc0bf0fb1037625e85e50106070464280dc88370b9c303854b0ea104ee17386070275105e2d58024882b381c3c78e4888270be4075438b87220e2c208c51508210b6637d80c900c60b62208c63302d90fd61c88143028e33340e6848d07e9103e5a587771689102e65c8cb4816702cc70a425b8dbe03aa115cbd50efe2f4a0ccc3ff033106e64a981470d52078439b8143092a123417386010e7206e442a86830d7627bc12d85750566003c11543f98fbe233c17d40bf8f9a230405f43f7872207ac2fc918487eb1aa43af86330049024e31b80930d9e14421f9cb3f03822e620f2c2df0e761adc06b8ccd0bee07921f8c147072243c404e857d00bd032e0a380cb0722017c246863323d106d60da83c487df2ef42e38bba87db2e440e08b3687d71edc36a8dea87cb0f445fd42b7856e01b21f1c42d22f50f865b5877b16ad0f7e5b5876d16d10f665b583d38ee62d9a1e8c77b0f1e314a1e7c77b166d0f365c8877b17490f2e5d28777173d0f1e5eb876d17a90f161859230877b0ffc1de43c399921e3465a42f589e60bd439a878d0f1e39aa1dec40d19890ee65a5876d16910ede0e084091ce10ed61ff8db687672d243bf8b4685ab2e843bf8ba284a745741b040bf85aa02fc03f825313f607621d8c3ff1ce10ebe2048326875b13440b843ab968a07045cf43a9993e070462e434d9696020c5d2419387fe0d32014c1db0051016628f8058804f064c013430386060ef2199c2c70665078639b81e08747008401843978dd60e8a0a4c39105c60e2c02f848f0e9217e40318149083d0ade3bd82b687170b8c02f874a870f12bc2568e4687071e343c78dbe868f0d1c6d043558ee636921a3c7891b3d0b6617186c10e9101b65f883ff17e500f60a6803d01e9008601082d9233201b20fbc4eb0f2e1c040fb4343870202943bf8c2c80db119c03642cb98221db4607425b8d0619fc2d089570686191a11dcbe90efe2faa0b5cbbb0efe2ef2036c02106aa0b641a3810d258a01b418d82b3070e02bc30087370fda1fcc12d816b04761dcc147cbbb16ce0b2c60e423b977e315c61d8bed17123084147815121f611b411d406d868e00840868e1905b20d549628387006a02bc300814708de01b4063838b06360acc4f783831b221dcc61b8b47064e2f4a1c5cc5718762f5c5a5839b17d90e1e1a3838588de080a1c1c64707c50d861b08bbe87032eec0528c2a86db2eec8ec8c2a86d32d9c3bf8b6886cf30ac6118bdf167a0e6c5e4435d86ba1dcc3bb8c4e86c330bc8ec8b6a86ab0084086919106120d5405781fc86bb314c3c48c5686ab0d6c1ab83550eee30a402e8c1a86b72d943bb8b6a86af2ee43bb8bbe86ab314c6178b6b022230821a9cc53081a30820b5c16b221615ec33d434d89b243421a3ca1500410d0e0d9843285b70be40c3406da30a1d24264932a804701b401140a7896212bc6d9402189e6029c2378685236a0d0430081470ad6008434a82db06860d165fe8b3717b22fd41cd8bc286871e3461b8be9168e09945e9434184920cf63c6878718a90cee2d68a24866b0e440a480250c660862199c2d1059e31f2198cda30efe3682193c4b300950c962da8a2486470e4401240a7814e0c8618e831f97f61e245fe431d8f1a1e3c62740a7860e02bc0538bfb17e21ddc60081bf25fa)) (q (ReplayFast.packedGroup 6 0x47c0ba40a78f0e2e1c05381030f0e082c5de412b80ea00c408380a7030602a431b92f304521b44373849900c2052c2d5867907f606d40958cf6836b2d5c13a83468307041c0538031068e2dd45d5829916ad029e03a8031014e0546054863725e608a4373849900c2052c2d5867a814f05446b6407580ea029c01884d7238a040c87886d11906060c03684f510f2203c5d5834716ea01ce14380728307320c3c3826d09ea0d1c5c38223052221e44078d69177905461198787177a2e1c5f581f1036901d623d8875092e1bc41a686cf0c5e0894187925d00ea3342096c4d709ea21e48ae8262814f00c40538103012602a4368812d00da1e1c5f58279066104b61a3822302560a1c6488b4c8257060c17c812a814f00c408381d509ae029c1a382f702a204ac11984f3050e080423d812c83ab01b43c3826c814f029c19a84f505820bcc43c878722ba0752095c12b03ca060a1a3cbeb0f0e2f6219accab0f0e32820a8c4d702a204ac27a887922ba0d8c0c1cc930f0e325a0a5c2290296060a100c6f721f9071e2d681c680c70dfc10082b1054e0d1c0318c9d06690e1625983b0817f02fc65f83bd1ce20ea21abc2a91c3d0a6614381b4836f01841ab41b585fa10a20d3d25d07ce06d40db85b507b905360d481a705320534005919a86af19fc341862f082d0b1e25983b684e70d5c71486d91bd904861b180cf01b60b1c14282230241078e27a8879231a203c0c981e304e503e621280f88583135c27a887922ba0d8c6f28d8d0332379a0eac3630202365c0528dee80eb09fc160827d00ea0aa415c91a903a90666257819884bb097464786d918f10e0e1fe911e85af062c16b424d89be09321abc44707d50d561cf835285eb0bd42b0405d888e01720a0c2ad02810d3628f841080df038c03743478dd20f8a02cc51500b102ce11980b282430bdc090433f9842090c617424788de00c2097c2cd025e091a198ccc107fe331a123c287048d0c7e04b893d1b350c76111886f06c506d631b83e7036a15240c143118bfe05fa176c403185d0b7e1a68c2085af02741e085cf1309056e26b815a85671d3c0a484848297052c2eb425d8dbe115a0afc43b18a104f6396883d0ebd04d62e3811a818b097464440199b022f72000c2e10032000443540a182be028200cc2e1044e04d40629209027a0062050c2e1014210d4979425d822631d2003c2e30d6e1d2c24787490e5a107c00341d185c646620dac6370cfd02860e880a905720aac0db88730141039e21f8084818b039c0da408187e6305201bc0c5010200da094c4d70251095e1dd83bf0cf109261ed825682fb0fec8fa825c82cf05f46164117822e1e3c205415387861e3c3c48cb6816700c402ec0b302ce054c034809700420174026811304922e8c3b68ba48493092402e804d05fa13741dc81c10f9645748ec8101185e1db409b4253830a304202ec24902260524129805d0ee611bc615425380422d2c5d281c104a61f2a124c46f07a62dac05d814906d1054e0598167012e0084124815303f909264dc81130492103c1ae80d70bb22e7c1218c2884931ddc1048ba482cf02cc0b3804d049211bc6108773183909266fb838482cf059c124829f98361ddc610424982ce02ec60e87891835059e0b3844d03f9071e2fd8682836713748ec8403033905f62018c0e82cf13ac0ca81538176086a059c03108de02cc1a081490c5904de0528c2c8167025c0348137016611bc0be8e110f0e396410381cd1b0d045e2058787199502ce3c7846f016632cc05b8117082904de09b81530f1e1e2470941378042454205fc4b3095a321a04bcba7012e01a409b82d7049206cc1ab873712a602441d1811305620acc176847b02ce071c3b68cad1b3231cc05f8362838f32ac6e28d97071636ea0d9c1b30eda2efa0d9c29f177a071c06b80b70bb2120c0ee84dd17162ebc0d98bac838f044c63885c708de1d9463981c718de31a4180838a853f32ac64c8cad0b8e035c13880b709b6316c2ec8ca7194a020c0c28483194509260268136841b0be40f2c0cf030d07765de82711765071e638827118d904de09b8787175506ce04181858812061209bc06909e604dc08d41a188922eaa09bc0970e1e0fba04bc097009a03065dd8773177d025e09b80690342025c060874f0e8e362c0d98da11b7a36c4179877b1b86049c6ca80cf076a061a0d9c74f0f1a1dcc6ce8d9b1b4a03ec0938d8c834304dc0608149034210dc6d041a182921e341aa4167896612b4636409799421e346544079844e0b8c07080f5199e093c4758079012d04de1c1834681830cc43c6839c80d301a418e810d175502e627780e3088901a6034831d021a2f0a027c0e3009e0f02021c2550086110c6e74069821a04dc18e81c702ce02e406082df00d102e6051842d00b613cc05c820d03b9059e18e81c7026e059c1f88248826f04340e3831d026e0c7c0f28310826f0c740e380c1026e041c0d0874f063a071c09b8248834300c426b829f04920b8c2a0806d17e213d48be83ec826f022c2cf8cd08183043406081bf063d03060df810d02920922034c31501c60274878833f0afa06cc03440b9826e068404e80b9018108361068bfa87d30fa40c441c7838e0434316445d8db22fb20e3c10d038d1166600877717f5071e18e8c01063a11bc0188bf303f2) (q (ReplayFast.packedGroup 6 0xbf45cc8be103560162094cb3b17ba356c60a410198c201c2078cc21169630ec1d7848318210306089807101ca000c06083d902020e8c70c81290ee603c2094cc2116962e941c28c2e8203044c16e800302524b140808773168e30dc6ad8be882530b7406a800305fa4b1408087330ee62e845f481ab059a0162080cc5701122fb207cce1901e21dcc6108b6b177e066461740f1851e315a077cba5067e2d2a072c00300e213cc0aa8df70bfe1a141f08985016202e449e87cb22ba0d843bd826281730f3c5a540b197ea1dec61d407397da1dec5ec407180e2000c08681f880e301c4001811303f101c6001804b0fb21f3410183b9127a11ec02bcc390eda30ea029c16705961db4176404b87be0d843b6879b026e2ef2001c0730006015c029804b25fa04c401480ed0062135c058878f18522e7c0388b4481632fcc5c88b3717e203745fd404b80961e3c039805700a602e42a38be704460a140df803109ae1e3c2a38be709da374404e861721e21b445dc80b11852306c13781e28173012c3c7805316ca1374029804b0f1e2ee4039800300ae30a48ec915d10f245440f380af070e09bc27a40b1837e112c05c404b80e6000c02b805317f62eac5f984d9080e02c45ab84ed05ae2cdc6e8804b17e902c6088820917e202bc5c840738006014c1834003821a000a031cbb317c20a645be4003942a044c03189c31ba2000c3c18057017600c40298b4902be01b423d8c3880db135c025406380061e0c02b805300c601b40398b5104122d3a039c271017600c40398b2f04122cc2039c0731732356c5c7407380e6356c053c209176501ce1048ba880db0b7436788750de217f42e6848d0d6604fc9734063974608245de4003942a044c02980631852015c1148b9f017600c426b8b4500da000c038c385183501b60298b4500ae02ec0188c5101f211ec61a40638226014c5b28057017600c45a2806305ba09c461a8d5b028a2f9c34a85fc80c7014c5dc8b6500ae02ec0188b9f03560bf41668c510e6201640c08be680b3036c18e405780a60c8408683092322014c02b81130441015e029821700ae0b748cc805300b2474c5dc4059896603a426e805300b21f648ae87cd10f224f40bd807f00c61e241d58c35183605dc24c817d09e9018e6278209174101668ec836d0f1230a202bc21b00a7015c086805280af014c4dc80530466099c02c806d00ae065c0538cd905aa065c08992c50766494415580b100c61dfc61580711839018e60f83851859015e036836901b6099c0b5806305fa04043ec88c10f9a014c0898a150766374416a82cf01de01cc398805715e901ce3ec87cd127a37448ae8879187211e40b384f480db01b402cc05300b208ec1b480f101520bc4368803100e6053c07240f180b20da406d823b0446014c133830902d602d417b806302021f648c882d515ea1cc462a82891df5018e1a1816a80b3014c18484f300b21fbc155807d07b90166029830900c646446e880bb006201641338233025603c42da814d0d060fec27a887922ba363c1b191d917bd03c601880f102522ea45988d5b08f62eca094c0db05fa47643ef812d165a2db45b98b87059e04a2096c299040a2e3a095cb6916aa2d445a78b2b0e620b440d580d9140e1f2c49e847b16bd04a60d582230e620a92078cbb117be0a645bd40b1a5e6126424680a90df618dc1a680610be219ec1eb854d02d901ce11182f904ed01b60c0805280c7044c029c07300da13b4029806317fa2fcc59b80b117ea1324188817f02862fc42ec8243172102c6194839b006246d45ec406380c60fd417d815b17e62cdc5c8838517e101b607891b50162014c03980c900620d345ab8bfd17ea12b41948b3705d20554135806d025903c60298b5717b20be411180b117fa0a24044803107460bc45c88bab16ae036c5f98263016a02943ec8efb15e902c6029807300c6062c1d282fb006236bc0368b57041a2f62029c0730f1a03c408190f1013a13b42be861701622eec6158b4700a62fa48da80c9010e00c461b809f127a05143e58695231a026c0c98c1c80a70e44111828502521a54029890b186d04a60a3811f840e2e82058c4f301e201cc17d80b081e31e34039839101e22d9c08f8be9236a0d340648031186e30ac0948bbb25e607ac135848d0bf20ba42178b470d2a0512094c4dd23b206643ec8c1d0f9a0554145411f8f1a03c408f803107460bc45d082071775047e078878d050a2d9c13c86d1015202d45dd83811df60482078c07300c6076c1fa818b074a0bec018812905a637340788baf16a22ec45d483ff03c903c60788b950332359a078c207172d02c604585f9011616ac4fc407380e60d0203ac34d00e9029e31b80a9062606bc1ea80b1118a098466c867b031a075a03ac15d02f207ea039c4f300e601d403ec313015218dc114853d0dce018437b81a680eb01cc03a82330a8e016c04e808b06760c5487880e30e76021c00b807d0d220a74162407580ea2eac241847b18ea03c203ac787090611ec03a407388de01cc23d925d0a8e120c0538c75175603c65ab8bf303662fba053c78700eb2ef45b48c2d181e08c40d9407380ea04ac05391c516ea0a8c1998031068e43c4368808b0bf6040c26b80730116145428c84f507f606da039c5170a2a21e443d880f0f9a01cc635831f01e2) (ReplayFast.packedGroup 6 0x12340e6813d0dce0174034809d0882034202ec059003a014c012878f004211bc01884d7039a1d3c05b8007017d014e010805280b3008400c8306804b001c00c8003004a012c02c84ed0b8e32ba02cc0250042001c00c81070815012e0108007003213cc18184ed02a5009600e8021000e0064279830700a62fec5ab8dd1166e02dc3a780d7085a06fc06c8bf117ea17645c880990062056c206842117e6020c76c8452803b0074010c04b004a0064279868500421cdc05b85c701ae1d3c1e685d9016211bc241803109ae01643bd82df0181016626b801901722fc41638bee809700640fc8025800e000c012804b0f1a01645a983a716cd01660258787004a001c5b4404b804a001c00c8b56800f012c00380f7003213cc183813500a700640018bd10f1e2f0a025c007003b00641904007803a006427981f90d0a008439b80b70eca171c3a7807308de00c400386d100c5008600c800308a22f0a00ec01d09ba036c00c800300960e9c03d8021012600c404b805305fa11ec02c842500ba03fc3ec87db0f42062403687870906059a03dc01d00960e9c00c800308f611bc018805300b201ec04b80a924ba1b44209834680f7017400c804b003a11bc01883a708f60164212805309ba036c17e80ff0fb21f6c3d08189086601b65f9824917fd017600c804b003a11bc01883a708f6016421280530462137406d84f5030e21e415082f322ba218c4048bf307d203f202cc01918721e1c5fa40538032033c05183468097007426e801900062f0c3c38bd503b60bec5e4809703322f1a00ec003003a01640a1848d25e6025c17e84ab004200c430081470722012c093805f00a618cc067875f030e15dc1fd867880b30174178803101521b4400e804b0e8e1d3c093805305f2033c02c80eb04b1016602980cf05f20162031c2f900c501760018097003a0064025874f024e02cc029805d17fa03ec5fa405d8f1a047a02cc04b0e9e37340c3405380322fa43c68bd880970064001833d178500761a08019803a012c00c810d06b5007600e84a3003a006402c806d009602dc14f874f000602cc02e809705fa1d940298353081a30d45f392a104b5014e02c801d003201b4025800300ba025c3b282fd0166116c25580530eee07945f6406d809600641ae40598032012c0fe405397ce4a8416d404b8612024400ec01d05ba00640018bd10eee1fbc5eb401d8032000c5e8878317a9006602582dd00a6006431882b10635006600c80530006128c034801d07b1014e00c8003021a2d4a00cc04b1bee000c029874f094602cc04b811305fa01643b28737000e120c368868b00c62cd41648019171d018e1b180cf0fb203ac3e680808033137427a818710f6033c00c405980a6128c02580f71bee007407c4053809637dc00e800309e62f5c3b98bd300a6008403f40538226000c0258b8d1bee2f1c26e8b33070a2f22025c059003a080c25180b3000611ec18b80c509ae01a4025915d10f2014c27a4059803a000c1e3401d822626e401283092322000c00e804d17190096001810300d1007600e80bb0062374400184f3004a013403e8bc916a6025c0d9848317890096001802507f6018c02c809680c70c240d34059800601341028b70804b000c012804d16a5009626b819d00060d8c0128bc117be128c8ec8096804b000c92e8097014647645e4401d809a08ac001c003004a00743c787771801015e2bd827e803b009400e800307c90096089805705ba4664001801d00ae0d74086835b081e09c402c893d0f9a21ec3e7885d0f96030c6e880db1c320094031829f00f60e8c03680f10e660d5203dc01d00060f2a031c01d0006103c0128057015e0f2a012c003003a015c1ae810d04e2016449e87cb22ba38640128361053e1ddc1c28c2880b300740018282804b015c16e84cd0e961a5400e800306ba09c403180a71869007602c8057025207840018101079a000c02b8129004a016408381e125fe055424481650d521344070873909e603d400e846f00f500960018101011a009415b812a811b000c08080b9004a016402b812903c226142ec80ef0ef62fcc1218bf0804b016402b81290bfe026c4d686a9011a08d401285a10cf501de03b83488257000c05c80b104a20c9a094c101000618b203dc32b00f5040602c89c300af000c0fc8129048e04a408081131912000c1dc805700da014e24180528253000c1014101800611ec101407f8dee06e2038c25d0265016602c8107000601fc02c810d09e61a146e880b901b20404058893d01861f2c3e787cd10ba21ec03887330ef6136c5f8824701e310940ff84f480e3000c0388059021a06842798685048e000c05c81010162051434a814701e20f32080c00309e611ec34240f1840e3002072c45d18ad01fe038800309e605546fb85ff013602e434289850d2a02c4031c145048d0166038800309e6386407280590d0a018c97f80b1091217642798685090603d403f80c10ef62fc40c28bee8183094c6104063a38a01660898071018209c400180e51c3201645958b5b16be0ebc2418b5880b3030407280031c3201c43a08059175e2cc40ee83af09062eb202cc0c1048e0bf403880c104e203940018e1901e204040948059167e0e2c59a40598e6609c4167812b17c2018c02c83f90b6a185c3f4412b875e356c2418bda80b3)))) (q (q (ReplayFast.packedGroup 6 0x1bc1738609216204c4117801b0712004c04781570d95020e051808300fd019e39c806681a3029c0688bfd0ef2315a068c0a70f161dc460040cfa222445c1b79066818b0094029820b00ed004e15f86af0025019e39d803c808b0114829819b21cd01160c8818f20f900e6062806700720112062c067018a0de41b5907c818b41d41b9912881830d7c857857f00a1029e0608b65021e029a060c0a702322fec0608c53018a1dd462740c3850a088c12240c1818200c423480a68183029c5fd80c100422d140618c4f065211d461a40c380422d1405384e9018206c45f382791ab61b4461a874d00460a9c5dc839902421cc462840c1818603045fd40c3819e314c0618bd0819f031462780a702322fec06880a717a2033c0628c4f05c61b0c1618c3517ce03ec234803081a31e0462840cf814e033c08c8bfa819f029c5e880cf18a203143c08c4e819f130c10a40c58902029a061c0a70ede1dd46288e79189d030608c80a6817f043c5a740b98ee2019203dc76b0ee201642e38068809f013c032407981721a1403c807b024e012a05cc02500d20a3405540b38f0a0162058c54d0aa61a0a04ac0690efa029a001c003012902ae0018be4814f000c62340a380063062050c003186502760018b628103000c5ce407f80062d0a03bc003170101b60018c2680d3000c624406580063132020c003181100f603b806d00c900ce448843880470c4c421401785ce078400b8022801b040c0064027804200c42378115004d00a600180690049009e025802700f20084018846709a20ba40b28489018e4cac338804104321a12013c00300f21924010803108da119c01480330c2a072c01e8159004e0bc40e740278006072c30a8029004200c466881a500fe448c861906d21c2073c02491b52326446c1ba856306b24a34013403d800600f403fc9cf236a073a01ec003224641b488a837b1c0238ec3c08e3c806701e4010803108da119c01480f5007a00cc0b281552656234c0d4807f235a01ec06f407f800638046b982111a3901f60018bf9173a081c5db407b80062f3c5fc8293189101e600180a7004900a60898021006211bc014406980f6312a02ec003176e31345b182ff184d00a608a805d039e0174014810705ca008401880e1037a13ac8da83030c6e097c63183d480bb00a4010803109a212240a186070bee0bd4189816e8097000c11c402980062fe462480290f02312a014c003020e2d8c0578c1900062edc2b58c470222309a010c1130003041c001805d022a2fe4040800300520454010800117f2012c5ce805d0f0a311c05080688097000c02e811517f20204001811500422fe4000805d0126012a02ec05d0052171c000c0030002045411c4001805200843a08739020e03d403c807d044e0004157407d800600a408a8107012e01fa03cc029022a00840709165012e02aa014c115005101de03b80790f0a1dbc73540799c421dac71440779cd239bc3bc8e2680db1e043be87691c49019603287710eea388a032ce2b0f1639b2014c003179e044c001802500521e143b7806d00ca00845f28c4d188e024c081807d01522e745b18b810da2033c4138811101604bc350847b186501b60328025005200843b787850006311c92e8c4c80cb000c012821f0053000c625802500520194083800316c610745f24065805200940368021088e013c18581650912019435985ef0c6a05a42d086f500ee067c2c48483034500a6001806d1896000c0108029189901b6036802500061dd4624406d820e000c5b18c4b18922fe4626806d01122f92036c00318920ba4268802107ee028a010c11500062edc0898003004201b40468079013a2e74056c003040e2fe204ec00317f2000c3c2820b188e02b45c040798b8e0162036c10700da044c342406d804201b4089800300f2000c04e808c8157000c04ecc4b00ff1d3c6194079843e0092036c09700f2008403f806d0e8210c4070809d05c2089c6678d63090e149c97184a680ff00840898025011a000c03f8c4b02aa029e62480a38f16311a03cc02100f2025c001874108620c3c051809d0226372a051c2e5044e358c998409d80060e3203cc079012f000c5b18c4901f62f9203cc003004202341a58078811b000c5e7407f800601e603c8c4a8043041c010407b8006012a010c11500062d8c03d847b0041012e3c28c4680430454001807f0042012c040c76f189901fe010807b009604540018c33096e1a842128bb70e821cc4223812117ca0c3c37887850e9a473c62380b5184e125c3178633014a476411284830fb230241af827d10b60d448d4843d215208f4852407b822a012c0108003043d01ce22a80e480db044c012406382c62712025c003009604545db404b822a000c625804b00c60082034c2111701018e001856b040e2e72025c04b00bb045402cc0031895012e025811500a7000c5db404b822a012a027c0030ef2311a025c00316c6000c6238c270222082460c80af173900960018bf88043044c001811517f100763b78c54800f0c542a382e7026243c43738006803304ec00c401b845a02aa00cc69702ba006a003c4ef009d000e010800307a2000c010801908b1000e0108007000600943c7801d0096014c27685c71961014e00e8021000e00640838116803b000c00e805900a602dc06b845b0d6e) (ReplayFast.packedGroup 6 0x1c3428001002e001c0018069004a004409380288023001c001804a80030004001c46f0021000600180010226012a001c01b00ca000c000807b002d006e00080ab002e171c034801b02121d3c1d6809d014203ec018401b802e00042e3806900061e2c0124011802200660108030802f009c0004013802e004c5f7401782320102009c04100261e2c2408c0c802700d460680130f02303a009c0130082029c18b9125002d004e02080190502004c0dd91608033006460840138032304400d804109d20a04189874d0da2004c0278d750f161e146068d771cf24bf40d88d5f009a35c2027c0410502013c3c280a6809f0104189810b181d013613c8bda8027010464d8cbb0216004a00cc019006b1204020401b821e010200cc7751819005e5f78b93040e2eb2009c78519790036069824e800f044c000c00700d20034000876900c900060098000801b005c008800d000e01fc02c8035003213ac0ca80a3013e001c0068017142a006601a80b900d1000600b80ab00220034003806900fe02341cd80a10002006402c400180fe001c000800d0022005c034801b0ed22854032401b810201a4055808d07360284111809d05f2036400d80590e621da4032877d014e0bc40368053160a476200dc0690033000c26481710171005e0038069001a00448da801900c90046006800700d20044032801700331da46308058802f1dc43b48034802300341848001013a001c034807f0022004c04691910102005c4dc8058802f0a5403b828901560b3c06c87310efa029c03a806d00a6476417e81ab0fb21e743e682370fc90046008808d00270134006401180620034000809d000e01a403f80890156004402c877d014e254c040809d006201a404480ab069a016434d82330026014c03a80a90c6e10ac03b82bd19c9004e036806900620ca4050809d03be029405a847900820d7c1a890a88023001c0348001013a02240558c61001b046c000c011010200041868007021a01e4071806900fe00340d7801709de006c04781d302060064018806d011a004c05380770652028c2108593014210042648382801b001c086868500a60434012820f014e00440408007010e012c00680af07e2491c02e4011821a001c3428011014206ec086807d0002021c39d80e3000e01a403f81f7003601bc0188329078a0232008c10d004a001c034802900020434012800700d2005c064801080030434003802500d21e2c000804a80531e2c0534017821a001c34240118f020162003c011021a005c0418011004a001c02780110106005c003809100c9001e00380930116016c19280c4800f00a42168006802f025401280110a8e013c008805f01060b9c04a830d03c218048c2848d020a031409c8063002d017e04a802500b2017c2a38010812b043400840838022043404180a70102084c012408381020044041810300a6043405640838022020c0868025012a2ce40618080812b0194008810d01230094324876f0069020e0088053021a0242008c0110146020c04a809d00ca120c020806d072a18940fa409582360044051807f00a60c145c280590946468c04680810976025a048c1df00f9020e00880a3013a01fc041811b012a285404040838022028c04e807f00a6020c05380912346027e03680dd0101024604180a7004a024405583970165024604180a7004a02443ec836325fa00c2048c7cd03821e14040813100b1020e10e809324ba00c4040841b01550046008809101060544029408380fe027404f80830119027e008804d0235024608d80110612029c03f809f01da468c02c80810122178c0468097127a1e94092409f802202ec018806d014e0274029861f23b202943ee87a3049a120c02040118022023404f8053013a01fc041c06d23b21f643e680828023046c0f480ab013a027c0298065048e0044036409f82360c14048811b00fe032c032809d011a466405b82ab05520c14273830122ba23243cd809f04fa1a9482240cb813a01fc05580cb22ba0d8c12340cb811a02de3e58083927a025a02fc76f00c9009e089802680bb0b9c30083f50286051c24684c903b100d602c8003814e017402f810d006a03548d1809d00fe02840298003011a020c49e4003a346043439b80cb0005017e040805f03a2044c03f810d013a014c6fb80a3012b0704041c7cb22ba4764036405f810202ac046811300fe03641668df701460b748cc8053137206ac03281c10e661f4a02ec0a700ba0006053805f004e000401881490d09017e053805f0d0a050c26480a1028e1a5403f80250156020c04a82650119020e0a184c9014201a405583f10736023202fc06900f202ac053805f01421d3c04682230d0a119c01886d919220274081807c80bf01fc01280ab014e020c34a868507220994046805f0f860252041c081004a01fc03480ab0136026404180f3011a02dc061c21100ed02de0348079213a1c74342909b0b6e0aca02ec02501560c6401280b700ba01fa05bc5c7004d0176074805d011a02dc0a381e70d2a099405040b7844602dc730809b18ce028205bc08101d20bbc04c80831d9a030c04bc47b0141017639b80810e9e02dc24180a1014602640418dc700820cbc84c40038006017204ac74f0292028404b8030811f07dc0f9406f857207ba00dc1030a8e025402c4013835e)) (q (ReplayFast.packedGroup 6 0xdc84f401580ba19a47274011813e027400180d30022005200bc09d000e023c02f8055001a006a00ac09d013e01a48418003223e034c035818f03520c645ba400d8052015c028400b85b21d2a004c24117a5001e04e804700be002400c808f00162fa45a38031001a023c04f8c3709721094034809517fa2d9c0038d5b06c60cb40698bd30fb2216c019400b80be023c004806917fa027c018800d0016005400380d30162108c6158021002e173c2ff801e802b0024047806917fa00340058681002a009c003c319000d005633f80610bfe007462b4011852e01aa006c009013e017c04a803102c20d3c0478c3716ce1094175806517d1002e02f802d0046005470786030016029405992371cbe095a005c02d0046005470786030016017c04f800900d200c4006808f00720094125825501a6004201cc08f252e18546b78003019a49ca012c03b190200ba011c05f013e00240168069006200340478023004a22ac069803f0cf2095492f824b005f01b40178053009a421a017d07f007244fa012c08f0006004c040816106ca160c056808904fe09a433780b88047017c04f800900d237848728011800e023c953400d811e028c04c8e0f013615043a38695007e031c99591af054e000c0209273000e00bc344807706ae02a403882691be205146e4400980be027c04e8047012200340118009215e0042004c0090005008e0138e5f0046001c13d87190e3e01dc01d857725461a241914011813a021c04087190111002600491bf00b50036006802501360042021c09d00be029472f90af01110096006802500231c3c0348010804b027404f805f001a024c3878df70a821d1c0aa82a9054e4cac6ec827d0e1e4cac6ec835f004a006c03e40258e1e0d141468024801b024c025805f013a01a40568073001a15040518391054e028466880a9038e018a006c09d013e1c3c011861501a600fc32285570086462400682a7015101ce0498069005a026c04f809d00be00c4056802300b6025c2a6807301a6095403a40238e1e000c00380230e3e02d401d407580ea1c3c5e583670042446a03ac70f016e0a4c1a2405b81061c8c38f806c80471c3c00180070e3e1c64011803b231201da027c04f00fe4122027c0bf219a00e486540418082431c03a904a80830104027805b2189020e0578083222e00e488c408380a6013c88f407fa09a01348254079810601e485b804f217101e604180bb007242d202cc0792296423402791448027016403f80130072431a020c041208d02fe0278053219d02be8339065009a41a200fc0af0021005e0eb8017003d029602f809f00df02948d7851500dd021e04f805f0671020e041904080f3021c8408039228101de03b807900b6013c89640bb80a6013482040578aea015a05cc70704e6022202cd04b208e016482640a79bd61de46fe405d80ba029a05bcbd317aa1e045e140b59ade4b02000d187000101ce0398000804f009c00040b3a5aa0002057c123000102b6060800080a3014400040aba5ae0002054c843000102963de80008147449400040a1a3e2000204fc4750001027623f8000812f13a40004095821e0002049c4190001024627c8000811f1204000408d89ee0002045c0e7228d0226044808b21120164846408b8026016c8a54089a26e41e401c9134810f0134029908880af170c01185ba8083010482440558b86008c01480570b7500a62e180230b89007e00f805f0061007e00f80691721007e5d0801f0f022e8a00fc029171a2e84171800109861e2c3ba874f014e2e945cc8391024e007c5c780fb169d00a65d08001052604540148b8f0db2088c64880be80532cbc5d087810eea0ca45d18ba517320324014404b85020002023c4fb000100b608a80008047021c046854d0a9216b42d8800100464a140448665014d008e2a4854b0b5a16bc96b808f0b6216b4043808d0a9a008c02585ad004616c402a85ad004613a42a4854b011a021c2a7854d0b6216bc0b9802d0fc6190c0488427008e11a41e4404b80aa022c82e402d80d600b401d862b2222445c02590668123077c96b806b02e606b402a9117227a44fc3a1871f047e09546f1408f823200f2046c5ad0b624cba044c0892261022e882804b220d022689e804b2109008e0288023084d021e2a4854b0b6216bc00092d7010e0174616805d0efa30aa043c5ad014d020e821804d207d0206041808100b601648344083a222419c009911e8103418c01c911280ff433c02d90c880eb012c865403b80ea44fc843804b226500b6035802d007641ca03ac0752256013c83b407580b601d203ed12120de013c88e407b8d1229b203cd0790082420203bd1352282012c8444075a0fe01048434073824618bc023406f80164b1a036d08b2292013c8a1406982320002032d0af04fd01861a68047239e141c37d806080c71a241d0405f88d20002009c37b00250176202801280b70de4009405986ee004a029c3750025013e1b98012809b0dc4009404b86de004a020c36b002500e61be8012804f0e3c0134035856a0502013c475237d00961498bc0800f001c009402186a2004a00dc0730061005e00b9095038a428200bc1c3039243a2008c01118b231543ba8bfe8023004462b876f17f900463b487811801001e067930120c60dcc8874003872600e400940018006) (q (ReplayFast.packedGroup 3 0x40068336800302ac000807a801b022c042800f0d1d002600180d300f200246bc825480130024041400b813e02740238007011e0014014800301a601e404182bb055a093c005803500131854017805b0011002e0028091013e017c0478069000e002c01e4005813a001c034808f013e017c0028011001a0342008c047011201bc02c400580be027404f800500de001c02f809d00d2023c0238017000a058413f8013010209a438c8df9015a029a002c01700be00c4023809d000e023c04f80830006013c03c871901a6113c13480bd008a004400a907d21ce0124015811d047a07b414d802f102e00fc8db91b3000a) (ReplayFast.packedGroup 1 0x2380050da2010c04e8007011e00140148047011a02440348067013e017c001800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35276 : (runProg 6 (evenMask 217) (s35276,get4 s35276 0) p35276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h64 h72 h76 h80 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z6606,(R u1 Z3 1)⟩,⟨(R Z1199 u88 88),Z4401,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2033,(R (R Z4858 u8 8) u72 72),Z2033,Z2033⟩,⟨Z2775,Z5712,Z2775,Z2775⟩⟩,⟨⟨Z255,Z3765,(R Z6854 u68 68),Z255⟩,⟨(R (R Z1411 u75 75) u92 92),Z4550,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5158,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z5956 u68 68),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4008 u8 8) u72 72),(R Z7583 u92 92),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z4706,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),Z5359,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3044,Z6134,Z3044,Z3044⟩⟩,⟨⟨(R u24 Z996 24),Z4251,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u108 Z1846 108),(R (R Z4794 u8 8) u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z5479,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u64 Z3277 64),Z6410,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z6666,(R u65 Z30 65)⟩,⟨Z1254,Z4427,Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z4875 u8 8) u72 72),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2801,Z5747,Z2801,Z2801⟩⟩,⟨⟨Z314,Z3821,Z7004,Z314⟩,⟨(R u29 Z1476 29),Z4594,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z5224,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2965,(R Z5998 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4032 u8 8) u72 72),(R Z7710 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4727,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5379,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3067,(R Z6196 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4308,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1925,(R (R Z4810 u8 8) u72 72),Z1925,Z1925⟩,⟨Z2659,Z5539,Z2659,Z2659⟩,⟨Z3333,Z6444,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z6756 u68 68) u74 74),(R u65 Z71 65)⟩,⟨Z1323,Z4472,Z1323,Z1323⟩,⟨(R u108 Z2173 108),(R (R Z4891 u8 8) u72 72),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2836 u103 103),Z5787,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z466,Z3874,(R Z7330 u75 75),Z466⟩,⟨(R u93 Z1497 93),(R Z4639 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z5283,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2990,(R Z6036 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z926,Z4142,Z7774,Z926⟩,⟨Z1755,(R (R Z4762 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z5402,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,(R Z6244 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1106 24),Z4336,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1961,(R (R Z4826 u8 8) u72 72),Z1961,Z1961⟩,⟨Z2678,Z5584,Z2678,Z2678⟩,⟨Z3413,(R Z6526 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3715,(R Z6813 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1366,Z4512,Z1366,Z1366⟩,⟨(R Z2241 u75 75),Z5078,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u24 Z2853 24),Z5865,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3986 u8 8) u72 72),(R Z7519 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z4672,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z5330,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3020,Z6082,Z3020,Z3020⟩⟩,⟨⟨Z969,Z4206,Z969,Z969⟩,⟨(R Z1813 u103 103),(R (R Z4778 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z5434,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3259 u128 128),(R Z6358 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u24 Z1149 24),Z4368,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1984,(R (R Z4842 u8 8) u72 72),Z1984,Z1984⟩,⟨Z2748,Z5645,Z2748,Z2748⟩,⟨Z3467,Z6563,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z6614,(R u1 Z18 1)⟩,⟨(R u24 Z1205 24),Z4406,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2041,(R (R Z4863 u8 8) u72 72),Z2041,Z2041⟩,⟨Z2780,Z5722,Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),Z3792,(R Z6861 u68 68),(R Z270 u8 8)⟩,⟨Z1417,Z4556,Z1417,Z1417⟩,⟨(R u45 Z2306 45),Z5176,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2921 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4016 u8 8) u72 72),Z7599,(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),Z4711,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),Z5363,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3049,Z6148,Z3049,Z3049⟩⟩,⟨⟨(R u24 Z1000 24),Z4265,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 Z1852 108),(R (R Z4798 u8 8) u72 72),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,Z5504,Z2626,Z2626⟩,⟨(R u64 Z3281 64),Z6416,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z6678,(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),Z4442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2810,Z5751,Z2810,Z2810⟩⟩,⟨⟨(R Z323 u8 8),Z3842,(R Z7119 u92 92),(R Z323 u8 8)⟩,⟨(R u93 Z1485 93),Z4607,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5232,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2973,(R Z6010 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4038 u8 8) u72 72),Z7735,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5384,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u108 Z3086 108),(R Z6210 u74 74),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4313,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1940,(R (R Z4814 u8 8) u72 72),Z1940,Z1940⟩,⟨Z2663,Z5547,Z2663,Z2663⟩,⟨Z3351,(R Z6499 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3674,(R (R Z6770 u68 68) u75 75),(R u1 Z90 1)⟩,⟨Z1330,Z4486,Z1330,Z1330⟩,⟨Z2203,(R (R Z4895 u8 8) u72 72),Z2203,Z2203⟩,⟨Z2840,Z5803,Z2840,Z2840⟩⟩,⟨⟨Z524,Z3880,(R Z7356 u75 75),Z524⟩,⟨(R u29 Z1502 29),(R Z4647 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z5307,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2995,Z6052,Z2995,Z2995⟩⟩,⟨⟨Z932,Z4178,Z7805,Z932⟩,⟨Z1761,(R (R Z4766 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z5409,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3205 u128 128),(R Z6258 u75 75),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),Z4347,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z5595,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3430,Z6536,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3724,(R (R Z6833 u68 68) u92 92),(R Z165 u12 12)⟩,⟨Z1370,Z4527,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5103,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u64 Z2857 64),Z5869,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z671,(R (R Z3992 u8 8) u72 72),Z7534,Z671⟩,⟨(R u93 Z1536 93),Z4683,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z5336,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3028,Z6090,Z3028,Z3028⟩⟩,⟨⟨Z980,(R Z4223 u103 103),Z980,Z980⟩,⟨Z1818,(R (R Z4782 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z5445,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u64 Z3265 64),Z6368,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u24 Z1158 24),Z4375,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1990,(R (R Z4846 u8 8) u72 72),Z1990,Z1990⟩,⟨Z2755,Z5658,Z2755,Z2755⟩,⟨Z3493,Z6578,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z6622,(R u65 Z22 65)⟩,⟨(R u24 Z1212 24),Z4414,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2051,(R (R Z4867 u8 8) u72 72),Z2051,Z2051⟩,⟨Z2784,Z5739,Z2784,Z2784⟩⟩,⟨⟨Z293,Z3797,(R Z6903 u74 74),Z293⟩,⟨Z1424,Z4576,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z5193,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2934 113),(R Z5978 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4021 u8 8) u72 72),(R Z7689 u92 92),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z4716,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2503 49),Z5371,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u64 Z3053 64),Z6156,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1004,Z4280,Z1004,Z1004⟩,⟨(R u108 Z1861 108),(R (R Z4802 u8 8) u72 72),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2644,(R Z5524 u103 103),Z2644,Z2644⟩,⟨(R u64 Z3286 64),Z6428,(R u64 Z3286 64),(R u64 Z3286 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z6683,(R u1 Z40 1)⟩,⟨Z1304,Z4455,Z1304,Z1304⟩,⟨Z2136,(R (R Z4883 u8 8) u72 72),Z2136,Z2136⟩,⟨Z2817,Z5760,Z2817,Z2817⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R Z7207 u74 74),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z4616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z5243,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2979,(R Z6018 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z904,(R (R Z4043 u8 8) u72 72),Z7743,Z904⟩,⟨Z1730,(R (R Z4754 u8 8) u72 72),Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z5389,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6218 u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1076 93),Z4318,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1947,Z1947⟩,⟨Z2670,Z5556,Z2670,Z2670⟩,⟨Z3357,(R Z6510 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R (R Z6795 u68 68) u92 92),(R u1 Z100 1)⟩,⟨(R Z1355 u92 92),Z4499,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2210 u44 44),(R (R Z4899 u8 8) u72 72),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u24 Z2844 24),(R Z5834 u103 103),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z533 u12 12),Z3889,(R Z7390 u75 75),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),Z4655,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5316,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z2999,Z6062,Z2999,Z2999⟩⟩,⟨⟨Z941,Z4188,Z7844,Z941⟩,⟨Z1770,(R (R Z4770 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z5413,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3209,(R Z6272 u75 75),Z3209,Z3209⟩⟩,⟨⟨Z1140,Z4355,Z1140,Z1140⟩,⟨Z1972,(R (R Z4834 u8 8) u72 72),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z5607,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3455,Z6548,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3738,(R Z6839 u68 68),(R u1 Z195 1)⟩,⟨Z1381,Z4538,Z1381,Z1381⟩,⟨(R u108 Z2279 108),Z5113,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2867,(R Z5875 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3996 u8 8) u72 72),Z7542,(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z4694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2433 u103 103),Z5343,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3032,(R Z6102 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z988,Z4231,Z988,Z988⟩,⟨Z1824,(R (R Z4786 u8 8) u72 72),Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z5467,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u64 Z3269 64),Z6372,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z1187,Z4382,Z1187,Z1187⟩,⟨Z1998,(R (R Z4850 u8 8) u72 72),Z1998,Z1998⟩,⟨Z2763,Z5690,Z2763,Z2763⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z6658,(R u65 Z26 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4418,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2070,(R (R Z4871 u8 8) u72 72),Z2070,Z2070⟩,⟨Z2792,Z5743,Z2792,Z2792⟩⟩,⟨⟨(R Z297 u72 72),Z3811,(R Z6982 u92 92),(R Z297 u72 72)⟩,⟨Z1435,Z4587,Z1435,Z1435⟩,⟨(R u109 Z2319 109),Z5208,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2958,(R Z5990 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4027 u8 8) u72 72),(R Z7699 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z4722,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u113 Z2508 113),Z5375,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3059 64),(R Z6182 u74 74),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4297,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1894,(R (R Z4806 u8 8) u72 72),Z1894,Z1894⟩,⟨Z2651,Z5531,Z2651,Z2651⟩,⟨Z3320,Z6436,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z6694,(R u1 Z44 1)⟩,⟨Z1316,Z4466,Z1316,Z1316⟩,⟨(R Z2157 u44 44),(R (R Z4887 u8 8) u72 72),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2828,(R Z5767 u103 103),Z2828,Z2828⟩⟩,⟨⟨(R Z352 u103 103),Z3861,(R Z7266 u74 74),(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),(R Z4623 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5266,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2986,Z6030,Z2986,Z2986⟩⟩,⟨⟨Z921,(R (R Z4048 u8 8) u72 72),Z7761,Z921⟩,⟨Z1736,(R (R Z4758 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z5395 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6226 u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1091,Z4330,Z1091,Z1091⟩,⟨Z1951,(R (R Z4822 u8 8) u72 72),Z1951,Z1951⟩,⟨Z2674,(R Z5565 u103 103),Z2674,Z2674⟩,⟨Z3375,(R Z6518 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R (R Z6807 u68 68) u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4504,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2217 108),(R (R Z4903 u8 8) u72 72),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 (R u24 Z2849 24) 64),Z5858,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3982 u8 8) u72 72),Z7496,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z4666,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z5323,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3009,Z6071,Z3009,Z3009⟩⟩,⟨⟨Z960,Z4198,Z960,Z960⟩,⟨Z1789,(R (R Z4774 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z5417,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3254,(R Z6280 u75 75),Z3254,Z3254⟩⟩,⟨⟨(R Z1145 u88 88),Z4362,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1976,(R (R Z4838 u8 8) u72 72),Z1976,Z1976⟩,⟨Z2734,Z5614,Z2734,Z2734⟩,⟨Z3462,Z6556,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,(R Z6846 u68 68),(R u65 Z226 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4544,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5137,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z2887 u128 128),Z5939,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z741,(R (R Z4002 u8 8) u72 72),Z7564,Z741⟩,⟨(R u29 Z1565 29),Z4699,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5353,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3037,(R Z6126 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z992,Z4243,Z992,Z992⟩,⟨Z1831,(R (R Z4790 u8 8) u72 72),Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R Z5473 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u64 Z3273 64),Z6390,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z1195 u88 88),Z4387,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,(R (R Z4854 u8 8) u72 72),Z2003,Z2003⟩,⟨Z2771,Z5702,Z2771,Z2771⟩,⟨Z3506,Z6592,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z6608,(R u1 Z4 1)⟩,⟨Z1200,Z4402,Z1200,Z1200⟩,⟨Z2035,(R (R Z4859 u8 8) u72 72),Z2035,Z2035⟩,⟨Z2776,Z5716,Z2776,Z2776⟩⟩,⟨⟨Z267,Z3767,(R Z6857 u68 68),Z267⟩,⟨(R Z1412 u75 75),Z4551,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5163,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z5958 u68 68),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z750,(R (R Z4012 u8 8) u72 72),Z7588,Z750⟩,⟨(R u93 Z1580 93),Z4707,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z5360,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3046,Z6138,Z3046,Z3046⟩⟩,⟨⟨Z997,Z4254,Z997,Z997⟩,⟨Z1847,(R (R Z4795 u8 8) u72 72),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z5480,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u64 Z3278 64),Z6412,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z6668,(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),Z4435,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z4876 u8 8) u72 72) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2805,Z5748,Z2805,Z2805⟩⟩,⟨⟨Z315,Z3823,Z7029,Z315⟩,⟨(R u29 Z1477 29),Z4595,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z5225,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2967,(R Z6000 u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4034 u8 8) u72 72),(R Z7720 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4728,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z5380,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3070 64),(R Z6198 u74 74),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4309,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1935,(R (R Z4811 u8 8) u72 72),Z1935,Z1935⟩,⟨Z2660,Z5540,Z2660,Z2660⟩,⟨Z3335,(R Z6494 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3661,(R (R Z6758 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1327,Z4476,Z1327,Z1327⟩,⟨(R u108 Z2176 108),(R (R Z4892 u8 8) u72 72),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2837 u103 103),(R Z5792 u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z478,Z3875,(R (R Z7350 u75 75) u92 92),Z478⟩,⟨(R u93 Z1498 93),(R Z4640 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R Z5286 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2991,(R Z6038 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z927,Z4156,Z7784,Z927⟩,⟨Z1756,(R (R Z4763 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z5403,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3169 64),(R (R Z6252 u75 75) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4338 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,(R (R Z4827 u8 8) u72 72),Z1962,Z1962⟩,⟨Z2679,Z5585,Z2679,Z2679⟩,⟨Z3417,(R Z6528 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3716,(R (R Z6829 u68 68) u92 92),(R (R Z162 u8 8) u12 12)⟩,⟨Z1367,Z4516,Z1367,Z1367⟩,⟨(R u108 Z2269 108),Z5079,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 Z2854 64),Z5866,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3988 u8 8) u72 72),Z7523,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z4675,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z5331,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3023,Z6084,Z3023,Z3023⟩⟩,⟨⟨Z970,Z4211,Z970,Z970⟩,⟨(R Z1814 u103 103),(R (R Z4779 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z5439,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3260 u128 128),Z6362,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u24 Z1154 24),Z4370,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1985,(R (R Z4843 u8 8) u72 72),Z1985,Z1985⟩,⟨Z2749,Z5650,Z2749,Z2749⟩,⟨Z3488,Z6564,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z6616,(R u65 Z19 65)⟩,⟨(R u24 Z1206 24),Z4407,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2042,(R (R Z4864 u8 8) u72 72),Z2042,Z2042⟩,⟨Z2781,(R Z5726 u103 103),Z2781,Z2781⟩⟩,⟨⟨(R Z273 u8 8),Z3793,(R Z6871 u68 68),(R Z273 u8 8)⟩,⟨Z1418,(R Z4558 u103 103),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z5180,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2927 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4017 u8 8) u72 72) u103 103),Z7625,(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),Z4712,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z5368,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3050,Z6150,Z3050,Z3050⟩⟩,⟨⟨(R u24 Z1001 24),Z4266,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z1855 108),(R (R Z4799 u8 8) u72 72),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2628,Z5512,Z2628,Z2628⟩,⟨(R u64 Z3282 64),Z6418,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z6680,(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),Z4443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2811,Z5752,Z2811,Z2811⟩⟩,⟨⟨Z340,Z3843,Z7137,Z340⟩,⟨(R u93 Z1486 93),Z4608,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z5233,Z2329,Z2329⟩,⟨Z2975,(R Z6012 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4039 u8 8) u72 72),Z7738,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4751 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5386,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3092 108),(R Z6212 u74 74),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u29 Z1044 29),Z4314,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z4815 u8 8) u72 72),Z1943,Z1943⟩,⟨Z2665,Z5549,Z2665,Z2665⟩,⟨Z3352,(R Z6500 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R Z6771 u68 68) u75 75),(R u1 Z91 1)⟩,⟨Z1332,Z4487,Z1332,Z1332⟩,⟨Z2204,(R (R Z4896 u8 8) u72 72),Z2204,Z2204⟩,⟨Z2841,Z5812,Z2841,Z2841⟩⟩,⟨⟨Z525,Z3881,(R Z7362 u75 75),Z525⟩,⟨(R u29 Z1503 29),(R Z4648 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z5308,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z2996,(R Z6058 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z933,Z4180,Z7806,Z933⟩,⟨Z1762,(R (R Z4767 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z5410,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3206 u128 128),(R Z6260 u75 75),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1114,Z4350,Z1114,Z1114⟩,⟨Z1967,(R (R Z4831 u8 8) u72 72),Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z5603,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3451,Z6538,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3733,(R (R Z6834 u68 68) u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨Z1374,Z4531,Z1374,Z1374⟩,⟨(R u108 Z2276 108),Z5104,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u24 Z2858 24) 64),Z5870,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z688,(R (R Z3993 u8 8) u72 72),Z7536,Z688⟩,⟨Z1552,Z4686,Z1552,Z1552⟩,⟨(R u109 Z2420 109),Z5338,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3029,Z6092,Z3029,Z3029⟩⟩,⟨⟨Z984,(R Z4224 u103 103),Z984,Z984⟩,⟨Z1819,(R (R Z4783 u8 8) u72 72),Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z5460,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u64 Z3266 64),Z6369,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z1167,Z4379,Z1167,Z1167⟩,⟨Z1994,(R (R Z4847 u8 8) u72 72),Z1994,Z1994⟩,⟨Z2756,Z5660,Z2756,Z2756⟩,⟨Z3495,Z6579,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z6624,(R u65 Z23 65)⟩,⟨(R u24 Z1216 24),Z4415,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2053 u8 8),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2785,Z5740,Z2785,Z2785⟩⟩,⟨⟨(R Z294 u72 72),Z3799,Z6946,(R Z294 u72 72)⟩,⟨Z1426,Z4579,Z1426,Z1426⟩,⟨(R u109 Z2316 109),Z5197,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2942,(R Z5980 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4022 u8 8) u72 72),(R Z7691 u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1594 93),Z4718,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3054,Z6158,Z3054,Z3054⟩⟩,⟨⟨Z1005,(R Z4284 u103 103),Z1005,Z1005⟩,⟨(R Z1867 u68 68),(R (R Z4803 u8 8) u72 72),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2646,Z5526,Z2646,Z2646⟩,⟨Z3317,Z6430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z6684,(R u1 Z41 1)⟩,⟨Z1307,Z4458,Z1307,Z1307⟩,⟨Z2145,(R (R Z4884 u8 8) u72 72),Z2145,Z2145⟩,⟨Z2818,(R Z5764 u103 103),Z2818,Z2818⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3855,(R Z7248 u74 74),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z4618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z5262,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2983,(R Z6020 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z906,(R (R Z4044 u8 8) u72 72),Z7745,Z906⟩,⟨Z1733,(R (R Z4755 u8 8) u72 72),Z1733,Z1733⟩,⟨Z2522,(R Z5391 u103 103),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6220 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1077 93),Z4319,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R (R Z4819 u8 8) u72 72),Z1948,Z1948⟩,⟨Z2671,Z5557,Z2671,Z2671⟩,⟨Z3359,(R Z6512 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R Z6797 u68 68),(R u1 Z101 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4500,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2211 u44 44),(R (R Z4900 u8 8) u72 72),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z2845 64),Z5844,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z534 u12 12),Z3892,(R Z7490 u92 92),(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),Z4659,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,Z5317,Z2381,Z2381⟩,⟨Z3000,Z6066,Z3000,Z3000⟩⟩,⟨⟨Z957,Z4194,Z7846,Z957⟩,⟨Z1783,(R (R Z4771 u8 8) u72 72),Z1783,Z1783⟩,⟨(R u113 Z2554 113),Z5414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3211,(R Z6274 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z1142 u88 88),Z4356,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1973,(R (R Z4835 u8 8) u72 72),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z5608,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3456,Z6550,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,(R Z6840 u68 68),(R u1 Z200 1)⟩,⟨Z1382,Z4539,Z1382,Z1382⟩,⟨(R u108 Z2280 108),Z5114,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2869,Z5879,Z2869,Z2869⟩⟩,⟨⟨Z696,(R (R Z3997 u8 8) u72 72),Z7543,Z696⟩,⟨(R u29 Z1556 29),Z4695,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z5345,Z2435,Z2435⟩,⟨Z3033,(R Z6106 u75 75),Z3033,Z3033⟩⟩,⟨⟨Z989,Z4235,Z989,Z989⟩,⟨Z1825,(R (R Z4787 u8 8) u72 72),Z1825,Z1825⟩,⟨Z2600,Z5468,Z2600,Z2600⟩,⟨(R u64 Z3270 64),Z6378,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z1190,Z4383,Z1190,Z1190⟩,⟨Z1999,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1999,Z1999⟩,⟨Z2764,Z5694,Z2764,Z2764⟩,⟨Z3501,Z6586,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,Z6660,(R u65 Z27 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4419,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2073,(R (R Z4872 u8 8) u72 72),Z2073,Z2073⟩,⟨Z2795,Z5744,Z2795,Z2795⟩⟩,⟨⟨Z298,Z3813,(R Z6986 u92 92),Z298⟩,⟨(R Z1437 u12 12),Z4588,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2320 109),Z5212,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2959,(R Z5992 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4028 u8 8) u72 72),(R Z7702 u92 92),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z4723,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z5376,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3061,(R (R Z6190 u74 74) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z1009,Z4300,Z1009,Z1009⟩,⟨(R u109 Z1905 109),(R (R Z4807 u8 8) u72 72),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,Z5535,Z2652,Z2652⟩,⟨Z3321,Z6438,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z6696,(R u1 Z45 1)⟩,⟨Z1317,Z4467,Z1317,Z1317⟩,⟨(R Z2158 u44 44),(R (R Z4888 u8 8) u72 72),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2831,Z5780,Z2831,Z2831⟩⟩,⟨⟨Z406,Z3866,(R Z7285 u74 74),Z406⟩,⟨(R u93 Z1494 93),(R Z4627 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z5273,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2987,Z6032,Z2987,Z2987⟩⟩,⟨⟨Z922,Z4122,Z7770,Z922⟩,⟨Z1737,(R (R Z4759 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z5396 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6228 u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1095,Z4332,Z1095,Z1095⟩,⟨Z1954,(R (R Z4823 u8 8) u72 72),Z1954,Z1954⟩,⟨Z2675,Z5570,Z2675,Z2675⟩,⟨Z3382,(R Z6520 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z6809 u68 68),(R u65 Z126 65)⟩,⟨Z1360,Z4506,Z1360,Z1360⟩,⟨(R u108 Z2220 108),Z5059,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u24 Z2850 24),Z5859,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3983 u8 8) u72 72),(R Z7514 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z4668,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5327,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3012,Z6072,Z3012,Z3012⟩⟩,⟨⟨Z962,Z4199,Z962,Z962⟩,⟨Z1791,(R (R Z4775 u8 8) u72 72),Z1791,Z1791⟩,⟨(R u113 Z2558 113),Z5418,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3256,(R Z6286 u75 75),Z3256,Z3256⟩⟩,⟨⟨Z1146,Z4364,Z1146,Z1146⟩,⟨Z1978,(R (R Z4839 u8 8) u72 72),Z1978,Z1978⟩,⟨Z2736,Z5621,Z2736,Z2736⟩,⟨Z3463,Z6558,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R Z6848 u68 68),(R u65 Z227 65)⟩,⟨(R Z1408 u92 92),Z4546,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5141,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R Z2888 u88 88) u128 128),Z5942,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4003 u8 8) u72 72),(R Z7578 u92 92),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),Z4702,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5354,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3038,(R Z6127 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z993,Z4246,Z993,Z993⟩,⟨Z1834,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z5474,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u64 Z3274 64),Z6394,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z1196 u88 88),Z4388,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R (R Z4855 u8 8) u72 72),Z2030,Z2030⟩,⟨Z2772,Z5705,Z2772,Z2772⟩,⟨Z3521,Z6594,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z6610,(R u1 Z8 1)⟩,⟨(R u24 Z1202 24),Z4403,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2036,(R (R (R Z4860 u8 8) u72 72) u103 103),Z2036,Z2036⟩,⟨Z2777,Z5718,Z2777,Z2777⟩⟩,⟨⟨(R Z268 u8 8),Z3773,(R Z6858 u68 68),(R Z268 u8 8)⟩,⟨Z1414,Z4552,Z1414,Z1414⟩,⟨(R u108 Z2289 108),(R Z5168 u103 103),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2893,(R Z5960 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4013 u8 8) u72 72),Z7589,(R Z776 u75 75)⟩,⟨(R u93 Z1581 93),Z4708,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5361,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3047,Z6140,Z3047,Z3047⟩⟩,⟨⟨Z998,Z4256,Z998,Z998⟩,⟨(R u108 Z1849 108),(R (R Z4796 u8 8) u72 72),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R Z5484 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u64 Z3279 64),Z6414,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z6674,(R u65 Z34 65)⟩,⟨Z1278,Z4436,Z1278,Z1278⟩,⟨(R u45 Z2084 45),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2807,Z5749,Z2807,Z2807⟩⟩,⟨⟨Z320,Z3824,Z7086,Z320⟩,⟨(R u29 Z1483 29),Z4599,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z5226,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2968,(R Z6006 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4035 u8 8) u72 72),(R Z7725 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5381,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3080,(R Z6202 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4310,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1936,(R (R Z4812 u8 8) u72 72),Z1936,Z1936⟩,⟨Z2661,Z5541,Z2661,Z2661⟩,⟨Z3337,(R Z6496 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R (R Z6766 u68 68) u75 75),Z88⟩,⟨Z1328,Z4478,Z1328,Z1328⟩,⟨(R Z2187 u74 74),(R (R Z4893 u8 8) u72 72),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2838 u103 103),(R Z5795 u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z480 u12 12),Z3878,(R Z7353 u75 75),(R Z480 u12 12)⟩,⟨(R u93 Z1499 93),(R Z4643 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z5288 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2993,Z6046,Z2993,Z2993⟩⟩,⟨⟨Z930,Z4162,Z7785,Z930⟩,⟨Z1759,(R (R Z4764 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z5407,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3183,(R Z6254 u75 75),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4340 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,(R (R Z4828 u8 8) u72 72),Z1963,Z1963⟩,⟨Z2680,Z5586,Z2680,Z2680⟩,⟨Z3422,Z6534,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3718,(R (R Z6830 u68 68) u92 92),(R (R Z163 u8 8) u12 12)⟩,⟨Z1368,Z4519,Z1368,Z1368⟩,⟨(R u108 Z2270 108),Z5086,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 (R u24 Z2855 24) 64),Z5867,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3990 u8 8) u72 72),Z7531,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z4679,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R Z5332 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3025,Z6086,Z3025,Z3025⟩⟩,⟨⟨Z972,Z4218,Z972,Z972⟩,⟨Z1815,(R (R Z4780 u8 8) u72 72),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z5441,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3261 u128 128),Z6366,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u24 Z1155 24),Z4371,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1987,(R (R Z4844 u8 8) u72 72),Z1987,Z1987⟩,⟨Z2750,Z5654,Z2750,Z2750⟩,⟨Z3489,Z6570,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z6618,(R u65 Z20 65)⟩,⟨(R u24 Z1208 24),Z4410,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2044,(R (R Z4865 u8 8) u72 72),Z2044,Z2044⟩,⟨Z2782,(R Z5731 u103 103),Z2782,Z2782⟩⟩,⟨⟨Z291,Z3794,(R Z6872 u68 68),Z291⟩,⟨Z1420,(R Z4560 u103 103),Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z5182,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2928 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4019 u8 8) u72 72) u103 103),Z7630,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1591 93),Z4714,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z5369,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3051,Z6152,Z3051,Z3051⟩⟩,⟨⟨(R u24 Z1002 24),Z4276,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1856,(R (R Z4800 u8 8) u72 72),Z1856,Z1856⟩,⟨Z2640,Z5521,Z2640,Z2640⟩,⟨(R u64 Z3283 64),Z6420,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z6681,(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z4447,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2812,(R Z5753 u103 103),Z2812,Z2812⟩⟩,⟨⟨Z343,Z3847,Z7148,Z343⟩,⟨(R u93 Z1487 93),Z4611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z5234,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2976,(R Z6014 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z883,(R (R Z4040 u8 8) u72 72),Z7739,Z883⟩,⟨Z1712,(R (R Z4752 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z5387,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6214 u74 74),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1065,Z4315,Z1065,Z1065⟩,⟨Z1945,(R (R Z4816 u8 8) u72 72),Z1945,Z1945⟩,⟨Z2667,Z5550,Z2667,Z2667⟩,⟨Z3353,(R Z6502 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R (R Z6773 u68 68) u75 75),(R u1 Z92 1)⟩,⟨Z1342,Z4492,Z1342,Z1342⟩,⟨Z2207,(R (R Z4897 u8 8) u72 72),Z2207,Z2207⟩,⟨(R u64 Z2842 64),Z5814,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z528,Z3884,(R Z7364 u75 75),Z528⟩,⟨(R u29 Z1505 29),Z4651,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5313,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2997,(R Z6059 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z934,Z4182,Z7810,Z934⟩,⟨Z1763,(R (R Z4768 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z5411,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3207 u128 128),(R Z6262 u75 75),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1120,Z4351,Z1120,Z1120⟩,⟨Z1969,(R (R Z4832 u8 8) u72 72),Z1969,Z1969⟩,⟨Z2705,Z5604,Z2705,Z2705⟩,⟨Z3452,Z6540,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3735,(R (R Z6836 u68 68) u92 92),(R (R Z167 u8 8) u12 12)⟩,⟨Z1377,Z4534,Z1377,Z1377⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5108,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u24 Z2859 24),Z5871,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z689,(R (R Z3994 u8 8) u72 72),Z7540,Z689⟩,⟨Z1553,Z4687,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z5339,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3030,Z6094,Z3030,Z3030⟩⟩,⟨⟨Z985,Z4226,Z985,Z985⟩,⟨Z1821,(R (R Z4784 u8 8) u72 72),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z5464,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u64 Z3267 64),Z6370,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1174,Z4380,Z1174,Z1174⟩,⟨Z1995,(R (R Z4848 u8 8) u72 72),Z1995,Z1995⟩,⟨Z2757,Z5662,Z2757,Z2757⟩,⟨Z3496,Z6580,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z6654,(R u65 Z24 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4416,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2055 u8 8),(R (R Z4869 u8 8) u72 72),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2786,Z5741,Z2786,Z2786⟩⟩,⟨⟨(R Z295 u72 72),Z3800,Z6950,(R Z295 u72 72)⟩,⟨Z1428,Z4583,Z1428,Z1428⟩,⟨(R u109 Z2317 109),Z5204,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2946,(R (R Z5986 u68 68) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4023 u8 8) u72 72),(R Z7694 u92 92),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1595 93),Z4719,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5373,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3056,Z6162,Z3056,Z3056⟩⟩,⟨⟨(R u24 Z1006 24),Z4288,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1873 45),(R (R Z4804 u8 8) u72 72),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2649,Z5529,Z2649,Z2649⟩,⟨Z3318,Z6432,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z6690,(R u1 Z42 1)⟩,⟨Z1309,Z4459,Z1309,Z1309⟩,⟨Z2154,(R (R Z4885 u8 8) u72 72),Z2154,Z2154⟩,⟨Z2820,(R Z5765 u103 103),Z2820,Z2820⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3856,(R Z7257 u74 74),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z4619,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z5264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2984,(R Z6022 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z907,(R (R Z4046 u8 8) u72 72),Z7746,Z907⟩,⟨Z1734,(R (R Z4756 u8 8) u72 72),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z5393 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6222 u74 74),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z4322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,(R (R Z4820 u8 8) u72 72),Z1949,Z1949⟩,⟨Z2672,(R Z5562 u103 103),Z2672,Z2672⟩,⟨Z3372,(R Z6514 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R Z6798 u68 68),(R u1 Z102 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4502,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z4901 u8 8) u72 72),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2846,Z5845,Z2846,Z2846⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z3978 u8 8) u72 72),Z7493,(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z4662,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z5318,Z2382,Z2382⟩,⟨Z3005,Z6068,Z3005,Z3005⟩⟩,⟨⟨Z958,Z4196,Z7849,Z958⟩,⟨Z1787,(R (R Z4772 u8 8) u72 72),Z1787,Z1787⟩,⟨(R u113 Z2555 113),Z5415,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u64 Z3216 64),(R Z6276 u75 75),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z1143 u88 88),Z4358,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,(R (R Z4836 u8 8) u72 72),Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z5610,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3458,Z6552,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3741,(R Z6842 u68 68),(R u1 Z201 1)⟩,⟨Z1383,Z4540,Z1383,Z1383⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5132,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2872,Z5899,Z2872,Z2872⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z3998 u8 8) u72 72),Z7544,(R Z722 u74 74)⟩,⟨(R u29 Z1557 29),Z4696,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5348,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3034,Z6114,Z3034,Z3034⟩⟩,⟨⟨(R u24 Z990 24),Z4239,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1828,(R (R Z4788 u8 8) u72 72),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z5469,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u64 Z3271 64),Z6382,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z1192,Z4385,Z1192,Z1192⟩,⟨Z2001,(R (R Z4852 u8 8) u72 72),Z2001,Z2001⟩,⟨Z2768,Z5697,Z2768,Z2768⟩,⟨Z3503,Z6588,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z6662,(R u65 Z28 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4422,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z4873 u8 8) u72 72),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2796,Z5745,Z2796,Z2796⟩⟩,⟨⟨(R Z299 u72 72),Z3816,(R Z6989 u92 92),(R Z299 u72 72)⟩,⟨(R Z1438 u12 12),(R Z4591 u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2321 109),Z5213,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2962,(R Z5994 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4030 u8 8) u72 72),(R Z7703 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4724,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5377,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3063 64),(R (R Z6192 u74 74) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1019,Z4302,Z1019,Z1019⟩,⟨(R Z1920 u103 103),(R (R Z4808 u8 8) u72 72),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2653,Z5536,Z2653,Z2653⟩,⟨Z3323,Z6440,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z6704,(R u65 Z67 65)⟩,⟨Z1321,Z4468,Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R (R Z4889 u8 8) u72 72),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2834 u103 103),Z5781,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R Z7312 u75 75),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R Z4635 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5275,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2988,(R Z6034 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z923,Z4133,Z7771,Z923⟩,⟨Z1749,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z5399,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6238 u75 75),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1096 24),Z4333,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,(R (R Z4824 u8 8) u72 72),Z1956,Z1956⟩,⟨Z2676,Z5574,Z2676,Z2676⟩,⟨Z3384,(R Z6522 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z6810 u68 68),(R u65 Z127 65)⟩,⟨Z1363,Z4507,Z1363,Z1363⟩,⟨(R u108 Z2221 108),Z5069,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 Z2851 64),Z5863,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z3984 u8 8) u72 72),(R Z7516 u92 92),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),Z4670,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5328,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3015,Z6078,Z3015,Z3015⟩⟩,⟨⟨Z967,Z4202,Z967,Z967⟩,⟨Z1799,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1799,Z1799⟩,⟨Z2575,Z5422,Z2575,Z2575⟩,⟨Z3257,(R Z6288 u75 75),Z3257,Z3257⟩⟩,⟨⟨(R Z1147 u88 88),Z4366,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1980,(R (R Z4840 u8 8) u72 72),Z1980,Z1980⟩,⟨Z2742,Z5633,Z2742,Z2742⟩,⟨Z3464,Z6560,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3761,(R Z6850 u68 68),(R u65 Z232 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4547,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 Z2285 108),Z5146,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z2889 u88 88),Z5947,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4006 u8 8) u72 72),(R Z7580 u92 92),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z4703,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z5356,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3042,Z6130,Z3042,Z3042⟩⟩,⟨⟨(R u24 Z994 24),Z4247,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,(R (R Z4792 u8 8) u72 72),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z5476,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u64 Z3275 64),(R Z6406 u92 92),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z1197 u88 88),Z4394,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2031,(R (R Z4856 u8 8) u72 72),Z2031,Z2031⟩,⟨Z2773,Z5706,Z2773,Z2773⟩,⟨Z3531,Z6595,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z6612,(R u1 Z11 1)⟩,⟨(R u24 Z1203 24),Z4404,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2038,(R (R Z4862 u8 8) u72 72),Z2038,Z2038⟩,⟨Z2778,Z5719,Z2778,Z2778⟩⟩,⟨⟨(R Z269 u8 8),Z3774,(R Z6860 u68 68),(R Z269 u8 8)⟩,⟨Z1415,Z4553,Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z5174,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2895 49),(R (R Z5962 u68 68) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4015 u8 8) u72 72),Z7597,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1582 93),Z4710,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z5362,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3048,Z6146,Z3048,Z3048⟩⟩,⟨⟨Z999,Z4258,Z999,Z999⟩,⟨Z1850,(R (R Z4797 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z5495,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u64 Z3280 64),Z6415,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z6676,Z35⟩,⟨(R u93 Z1281 93),(R Z4439 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2809,Z5750,Z2809,Z2809⟩⟩,⟨⟨(R Z321 u8 8),Z3830,Z7087,(R Z321 u8 8)⟩,⟨(R u93 Z1484 93),Z4603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z5228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2970,(R Z6008 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4036 u8 8) u72 72),Z7733,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4731,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z5383,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u108 Z3081 108),(R Z6204 u74 74),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4312,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1937,(R (R Z4813 u8 8) u72 72),Z1937,Z1937⟩,⟨Z2662,(R Z5543 u103 103),Z2662,Z2662⟩,⟨Z3341,(R Z6498 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R (R Z6769 u68 68) u75 75),(R u1 Z89 1)⟩,⟨Z1329,(R Z4483 u103 103),Z1329,Z1329⟩,⟨Z2189,(R (R Z4894 u8 8) u72 72),Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z5798,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z483 u12 12),Z3879,(R Z7354 u75 75),(R Z483 u12 12)⟩,⟨(R u29 Z1501 29),(R Z4644 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z5290 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2994,Z6050,Z2994,Z2994⟩⟩,⟨⟨Z931,Z4170,Z7789,Z931⟩,⟨Z1760,(R (R Z4765 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z5408,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3201,(R Z6256 u75 75),Z3201,Z3201⟩⟩,⟨⟨(R u24 Z1109 24),Z4343,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1964,(R (R Z4829 u8 8) u72 72),Z1964,Z1964⟩,⟨Z2681,Z5593,Z2681,Z2681⟩,⟨Z3427,Z6535,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R (R Z6831 u68 68) u92 92),(R Z164 u8 8)⟩,⟨Z1369,(R Z4523 u103 103),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5093,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u24 Z2856 24),Z5868,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3991 u8 8) u72 72),Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z4682,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z5334,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3026,Z6088,Z3026,Z3026⟩⟩,⟨⟨Z979,Z4219,Z979,Z979⟩,⟨(R Z1817 u103 103),(R (R Z4781 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z5442,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3263,Z6367,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1156 24),Z4374,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1989,(R (R Z4845 u8 8) u72 72),Z1989,Z1989⟩,⟨Z2754,(R Z5655 u103 103),Z2754,Z2754⟩,⟨Z3491,Z6572,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z6620,(R u65 Z21 65)⟩,⟨(R u24 Z1210 24),Z4411,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2047,(R (R Z4866 u8 8) u72 72),Z2047,Z2047⟩,⟨Z2783,Z5736,Z2783,Z2783⟩⟩,⟨⟨Z292,Z3795,(R Z6876 u68 68),Z292⟩,⟨Z1422,Z4568,Z1422,Z1422⟩,⟨(R u109 Z2314 109),Z5191,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2933 113),(R Z5974 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7688 u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1592 93),Z4715,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5370,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3052,Z6154,Z3052,Z3052⟩⟩,⟨⟨Z1003,Z4277,Z1003,Z1003⟩,⟨(R u108 Z1858 108),(R (R Z4801 u8 8) u72 72),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2642,Z5522,Z2642,Z2642⟩,⟨(R u64 Z3284 64),Z6426,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z6682,(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z4450,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R (R Z4882 u8 8) u72 72) u103 103),Z2133,Z2133⟩,⟨Z2815,Z5757,Z2815,Z2815⟩⟩,⟨⟨(R Z347 u72 72),Z3850,Z7165,(R Z347 u72 72)⟩,⟨(R u93 Z1488 93),Z4612,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z5236,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2978,(R Z6016 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z894,(R (R Z4042 u8 8) u72 72),Z7742,Z894⟩,⟨Z1723,(R (R Z4753 u8 8) u72 72),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z5388,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3105,(R Z6216 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u93 Z1070 93),Z4316,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R (R Z4817 u8 8) u72 72),Z1946,Z1946⟩,⟨Z2669,Z5552,Z2669,Z2669⟩,⟨Z3355,(R Z6504 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R Z6793 u68 68),(R u1 Z99 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4498,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2209,(R (R Z4898 u8 8) u72 72),Z2209,Z2209⟩,⟨Z2843,(R Z5832 u103 103),Z2843,Z2843⟩⟩,⟨⟨Z531,Z3885,(R Z7371 u75 75),Z531⟩,⟨(R u29 Z1506 29),Z4654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5314,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z2998,(R Z6060 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z936,Z4186,Z7835,Z936⟩,⟨Z1765,(R (R Z4769 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z5412,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3208 u128 128),(R Z6270 u75 75),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1127,Z4354,Z1127,Z1127⟩,⟨Z1971,(R (R Z4833 u8 8) u72 72),Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z5606,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3454,Z6546,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3737,(R (R Z6837 u68 68) u92 92),Z194⟩,⟨Z1380,Z4535,Z1380,Z1380⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5109,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u64 (R u24 Z2860 24) 64),Z5872,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z3995 u8 8) u72 72),Z7541,(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z4692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z5342,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3031,Z6096,Z3031,Z3031⟩⟩,⟨⟨Z986,Z4227,Z986,Z986⟩,⟨Z1822,(R (R Z4785 u8 8) u72 72),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R Z5465 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u64 Z3268 64),Z6371,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z1186,Z4381,Z1186,Z1186⟩,⟨Z1996,(R (R Z4849 u8 8) u72 72),Z1996,Z1996⟩,⟨Z2762,(R Z5685 u103 103),Z2762,Z2762⟩,⟨Z3498,Z6582,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z6656,(R u65 Z25 65)⟩,⟨(R u24 Z1223 24),Z4417,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2068,(R (R Z4870 u8 8) u72 72),Z2068,Z2068⟩,⟨Z2787,Z5742,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z3809,Z6951,(R Z296 u72 72)⟩,⟨(R Z1434 u12 12),Z4584,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2318 109),Z5206,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2952,(R (R Z5988 u68 68) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4024 u8 8) u72 72),(R Z7697 u92 92),(R u80 Z819 80)⟩,⟨Z1606,Z4720,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z5374 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3057 64),(R Z6178 u74 74),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u24 Z1007 24),Z4294,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1886 45),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2650,Z5530,Z2650,Z2650⟩,⟨Z3319,Z6434,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z6692,(R u1 Z43 1)⟩,⟨Z1310,Z4462,Z1310,Z1310⟩,⟨Z2156,(R (R Z4886 u8 8) u72 72),Z2156,Z2156⟩,⟨Z2822,(R Z5766 u103 103),Z2822,Z2822⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3857,(R Z7259 u74 74),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z4620,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z5265,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2985,(R Z6024 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z920,(R (R Z4047 u8 8) u72 72),Z7757,Z920⟩,⟨Z1735,(R (R Z4757 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z5394 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6224 u74 74),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),Z4327,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R (R Z4821 u8 8) u72 72),Z1950,Z1950⟩,⟨Z2673,(R Z5563 u103 103),Z2673,Z2673⟩,⟨Z3373,(R Z6516 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R Z6801 u68 68),(R u1 Z103 1)⟩,⟨(R Z1358 u74 74),Z4503,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2215,(R (R Z4902 u8 8) u72 72),Z2215,Z2215⟩,⟨(R u24 Z2847 24),Z5857,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z618,(R (R Z3979 u8 8) u72 72),Z7495,Z618⟩,⟨(R u93 Z1527 93),Z4663,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z5319 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,Z6070,Z3006,Z3006⟩⟩,⟨⟨Z959,Z4197,Z959,Z959⟩,⟨Z1788,(R (R Z4773 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u113 Z2556 113),Z5416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3237,(R Z6278 u75 75),Z3237,Z3237⟩⟩,⟨⟨(R Z1144 u88 88),Z4359,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R Z4837 u8 8) u72 72),Z1975,Z1975⟩,⟨Z2731,Z5611,Z2731,Z2731⟩,⟨Z3460,Z6554,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R Z6845 u68 68),(R u65 Z221 65)⟩,⟨Z1386,Z4543,Z1386,Z1386⟩,⟨(R u108 Z2282 108),Z5135,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2878,Z5931,Z2878,Z2878⟩⟩,⟨⟨Z724,(R (R Z4000 u8 8) u72 72),Z7559,Z724⟩,⟨(R u29 Z1564 29),Z4698,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5352,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3035,Z6118,Z3035,Z3035⟩⟩,⟨⟨Z991,Z4242,Z991,Z991⟩,⟨Z1830,(R (R Z4789 u8 8) u72 72),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z5471,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u64 Z3272 64),Z6386,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1193,Z4386,Z1193,Z1193⟩,⟨Z2002,(R (R Z4853 u8 8) u72 72),Z2002,Z2002⟩,⟨Z2769,Z5699,Z2769,Z2769⟩,⟨Z3505,Z6590,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z6664,(R u65 Z29 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4423,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z4874 u8 8) u72 72),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2797,Z5746,Z2797,Z2797⟩⟩,⟨⟨Z300,Z3818,Z7003,Z300⟩,⟨(R Z1439 u12 12),(R Z4592 u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2322 109),Z5218,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2964,(R Z5996 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4031 u8 8) u72 72),(R Z7706 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4726,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z5378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3065 64),(R Z6194 u74 74),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4304,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1924,(R (R Z4809 u8 8) u72 72),Z1924,Z1924⟩,⟨Z2654,Z5538,Z2654,Z2654⟩,⟨Z3328,Z6442,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z6755 u68 68) u74 74),(R u65 Z68 65)⟩,⟨Z1322,Z4471,Z1322,Z1322⟩,⟨(R u108 Z2164 108),(R (R Z4890 u8 8) u72 72),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2835,Z5785,Z2835,Z2835⟩⟩,⟨⟨Z465,Z3873,(R Z7323 u75 75),Z465⟩,⟨(R u93 Z1496 93),(R Z4636 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5281,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2989,(R Z6035 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z924,Z4134,Z7773,Z924⟩,⟨Z1751,(R (R Z4761 u8 8) u72 72),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z5401,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6242 u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1098 24),Z4334,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1960,(R (R Z4825 u8 8) u72 72),Z1960,Z1960⟩,⟨Z2677,Z5581,Z2677,Z2677⟩,⟨Z3385,(R Z6524 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R Z6812 u68 68),(R u65 Z130 65)⟩,⟨Z1364,Z4510,Z1364,Z1364⟩,⟨(R u108 Z2223 108),Z5074,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2852,Z5864,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z3985 u8 8) u72 72),(R Z7517 u92 92),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z4671,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z5329,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3018,Z6080,Z3018,Z3018⟩⟩,⟨⟨Z968,Z4203,Z968,Z968⟩,⟨(R Z1812 u103 103),(R (R Z4777 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z5433,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3258 u128 128),Z6350,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1148,Z4367,Z1148,Z1148⟩,⟨Z1983,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1983,Z1983⟩,⟨Z2743,Z5644,Z2743,Z2743⟩,⟨Z3465,Z6562,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3763,(R Z6853 u68 68),Z247⟩,⟨(R (R Z1410 u75 75) u92 92),Z4548,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5148,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z5954 u68 68),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4007 u8 8) u72 72),(R Z7582 u92 92),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),Z4704,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5357,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3043,Z6132,Z3043,Z3043⟩⟩,⟨⟨(R u24 Z995 24),Z4250,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1845,(R (R Z4793 u8 8) u72 72),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z5478,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u64 Z3276 64),(R Z6408 u92 92),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z1198 u88 88),Z4395,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,(R (R Z4857 u8 8) u72 72),Z2032,Z2032⟩,⟨Z2774,(R Z5709 u103 103),Z2774,Z2774⟩,⟨Z3540,Z6596,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35276 ok35276)
