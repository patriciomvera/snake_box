import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s29710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314846) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 6420241649148895789096) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1135017065582280776) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 1153035863346249742) (lf 16040927441) (lf 16040927441))) (node (node (lf 7305658333200028598407) (lf 918829992434565166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 1144006672785342504) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1130538755796418572) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913369) (lf 9002893914660080746552) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147925139) (lf 109956397858883) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 7379517380278345973806) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 107760394633284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 9076861061328427384936) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 94562295316510) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1135006070466002996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1153022668803866632) (lf 16577781959) (lf 16577781959)) (lf 3424597))) (node (node (node (lf 1204363) (lf 117660831105054) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 783718700582027304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 9298122895628379537484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 891795195497594902) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 98961281540148) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 810742497369554988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1130511268542185492) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 9003083065844430651448) (lf 2072827) (lf 2072827))) (node (node (lf 10256777031044682629126) (lf 112156629106755) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 7822320302841473335342) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 138002668650576) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 127005338443943) (lf 963865983540641822) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 7896107283534492270646) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 1098953083654438920) (lf 15906726091) (lf 15906726091)) (lf 3162467))) (node (node (node (lf 78582687194285503361908741) (lf 900812295390167080) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1071952929991475342) (lf 9371765736944066543656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 9372081013107238862932) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 8560172045895129923620) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 43433863667727) (lf 963870381587324982) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 1135001672419377196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 137998776336406) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1153049061109858372) (lf 2089087) (lf 2089087))) (node (node (lf 1515669) (lf 963886874261880899) (lf 1515669) (lf 1515669)) (node (lf 680003) (lf 9371900848231422787630) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130538761970434152) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 7046766631) (lf 963870381587218462) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614601) (lf 918844280247222336) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 738667310608580620) (lf 139104127639725) (lf 139104127639725)) (lf 3309935))) (node (node (node (lf 1543626759) (lf 900814494413422636) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 918826688195428392) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 1130533257969762312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1153055656032239652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 663561) (lf 116553870237760) (lf 663561) (lf 663561)) (node (lf 499763) (lf 954857685445673004) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 140751447720016) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 139651063988320) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 954862082686713908) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 1152998479547695112) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 128104447402149) (lf 112156629106718) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 138546787237952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538450182190) (lf 6051198666989325418510) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539325)))) (node (node (node (node (lf 548871) (lf 4496818206) (lf 548871) (lf 548871)) (node (lf 15772016811) (lf 7379472340983537303592) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 9298113886230101524552) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 9076861011850404134926) (lf 17248919761) (lf 17248919761))) (node (node (lf 11342520455) (lf 95663954616366) (lf 11342520455) (lf 11342520455)) (node (lf 6936804533563976614036) (lf 783720897457799212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 1130504671069667342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986683961) (lf 936849883469054008) (lf 7986683961) (lf 7986683961))) (node (node (lf 1220741) (lf 963880282359513160) (lf 1220741) (lf 1220741)) (node (lf 4362575917) (lf 819750796135940142) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 1130534361507938372) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 1153056760375722092) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113757855906) (lf 954857684640038942) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 9298122882434240004148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 138549404860446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7379508369780556333096) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 963886874261880910) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415253) (lf 9076861016248450646038) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 98962489499700) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802505339063) (lf 819749695416352812) (lf 135802505339063) (lf 135802505339063)) (node (lf 778315) (lf 137998642118676) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 7674737355146901635140) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1144026463994478659) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 7896125293534955274286) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130537660848177232) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 127005875364007) (lf 819754091852234782) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 9003074032256896827400) (lf 68726792478797) (lf 68726792478797)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 954870334661230632) (lf 13221568645) (lf 13221568645)) (node (lf 4362461229) (lf 954855485616947240) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 1144052852273938528) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 936838888352776228) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11678113930) (lf 1135014320695902262) (lf 11678113930) (lf 11678113930)) (node (lf 4362543159) (lf 7896107278036934131756) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1130537656955863062) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 1044943972181147718) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253979) (lf 1135023667417153620) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 1135002771931267118) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 3825541157) (lf 109955995140126) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 109957605818432) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 9002839847275296391180) (lf 15906676909) (lf 15906676909)) (lf 3277175))) (node (node (node (lf 4764917767) (lf 94568939520044) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 9298077839840896450600) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 140754333794312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 891803991590617126) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3422740499) (lf 117653516083264) (lf 3422740499) (lf 3422740499)) (node (lf 516123) (lf 9298122878036193493036) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 1130512370469748792) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 9076861048134287851600) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 774711497837576222) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1144013269854847028) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7674584199774221926408) (lf 7449927751) (lf 7449927751)) (lf 3260743)) (node (node (lf 101716168319113) (lf 117653516173342) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053954476615417994) (lf 1135023662652096576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718443) (lf 7231862345302922264590) (lf 17114718443) (lf 17114718443)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 112161125400606) (lf 1138821) (lf 1138821)) (node (lf 7315234859) (lf 774711501327269928) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132676) (lf 963882476215320652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753462165712) (lf 882786896731209748) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 13490266249) (lf 1144009971319988270) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 783720899605282860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 137998239465486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 1153035866164822072) (lf 7047159865) (lf 7047159865))) (node (node (lf 14295670933) (lf 1144024267454660680) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 918829986595995694) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1130517868967493702) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 1368103) (lf 1144008871808172062) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 918834384642506806) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257833) (lf 8560181037701221892104) (lf 15638257833) (lf 15638257833)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 139646432993310) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 810740298346299432) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 117654187327566) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 7305739405685070168100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891447050372) (lf 1135014320561684532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 9297978762848117375020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 936856480538820676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870385950048390) (lf 117653516173379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 954858784151945262) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 138004547862616) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 8486322024707295297670) (lf 963869282075574302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 963870381587415094) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930162339885) (lf 7674485122781442850828) (lf 59930162339885) (lf 59930162339885)) (lf 3178861))) (node (node (node (lf 11074183301) (lf 1135014319756378152) (lf 11074183301) (lf 11074183301)) (node (lf 4362444841) (lf 1144006672785080360) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610133) (lf 1130485978969063432) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896983) (lf 9002947946860493013028) (lf 7986896983) (lf 7986896983))) (node (node (lf 122893) (lf 109955995164736) (lf 122893) (lf 122893)) (node (lf 4362543145) (lf 918828887218683948) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 1130504672680280102) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 140750776631366) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1810573) (lf 1135024762163740739) (lf 1810573) (lf 1810573)) (node (lf 55531042086981) (lf 7379517383576880857140) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 140754334629998) (lf 15638241445) (lf 15638241445)) (lf 3506497)) (node (node (lf 57728185999397) (lf 117653516058654) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 954875276826345536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 1153035863212032012) (lf 139104127590605) (lf 139104127590605)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 1144006672785195048) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130511268005314572) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 1071947978161979430) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 138546787123235) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9372080991117006307372) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130533261190987832) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1099005860212703320) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275589) (lf 954855485616750622) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 918833285265195060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1153011673687425032) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 828755251310133384) (lf 1135023662652096542) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 1144031961552699456) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 8560027918612425900046) (lf 17114718383) (lf 17114718383)) (lf 116561319460899)))) (node (node (node (node (lf 1138823) (lf 13086867486) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 783718698434543656) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 954875277631717452) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 9076861015148939018260) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 98960341893155) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1130538755930636302) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 9003056044246666379320) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 112163272900684) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 95663954591790) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 900815587817930782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 100062001102902) (lf 48933703852103) (lf 48933703852103)) (node (lf 1049465172316979368) (lf 8560226073697495678984) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 878297596123529256) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 819747496393097256) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9298122900026426048596) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1153022670682914852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154370575) (lf 900827140072210486) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925158) (lf 94563235004460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1130504671606538262) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 1062957271447437380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237129) (lf 138546787237955) (lf 1237129) (lf 1237129)) (node (lf 1441187619047702584) (lf 1144009971320078382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 17181925464) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 22542605918217) (lf 100059853537310) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9298122883533751631926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484331) (lf 6051207673089068548108) (lf 16980484331) (lf 16980484331)) (lf 3162479))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 7896107275837910876200) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 1062939679261392932) (lf 7986667575) (lf 7986667575))) (node (node (lf 663567) (lf 10939383872) (lf 663567) (lf 663567)) (node (lf 12416639145) (lf 963864884029276204) (lf 12416639145) (lf 12416639145)) (node (lf 16980353229) (lf 137999850078246) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1062963868517204048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 138546787385411) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 9371765743541136310324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 7046766601) (lf 109956397858846) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 1144026463994478656) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9003074034455920082956) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 95668450885678) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 9371900844932887904296) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1153055656166457382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1243039680132456466) (lf 139648916504640) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1564843) (lf 7822230230848925761582) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 140754334187576) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 1099009158747635800) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 1144006672784883742) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990151) (lf 9298077846437966217268) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831)) (lf 3359055)) (node (node (lf 1044936279962468488) (lf 1144031961552699422) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344237589254090412032012) (lf 918844280381472840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960233) (lf 828740402667782158) (lf 16040960233) (lf 16040960233)) (lf 95660598911006))))) (node (node (node (node (node (lf 155653) (lf 100060054863902) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 6641602578033813061672) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1144024264971239496) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936145) (lf 1044913185855569934) (lf 17248936145) (lf 17248936145))) (node (node (lf 1122313) (lf 95662746656814) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 140754333827084) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913337) (lf 9076680890955053170744) (lf 7986913337) (lf 7986913337))) (node (node (lf 14295408787) (lf 109964249645128) (lf 14295408787) (lf 14295408787)) (node (lf 1126004373065187498) (lf 7527091332868290822190) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 138001863344196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178773) (lf 1153055660595642472) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 900814488306286622) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1144013269854961716) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927)) (lf 3359063))) (node (node (node (lf 1335435) (lf 10939531294) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 9297942731852075089960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 9371909871923351961676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 936831191771381782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167751181) (lf 107214463942708) (lf 5167751181) (lf 5167751181)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 9076897063737167347768) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 1135019264605519939) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9298059828740921819182) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130531063778312272) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 100616656707719) (lf 95663954444318) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 900819987475267638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 140746615881736) (lf 16040943787) (lf 16040943787)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 900827139132686376) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 900812289283194920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1135024762163822678) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 7674737337554715590692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95667109314694) (lf 963877534855512118) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 1144008871808335916) (lf 1515577) (lf 1515577)) (node (lf 1126021967398977738) (lf 1130531059885998102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14093884496544902398014) (lf 9076861041537218084932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416360585) (lf 116554675683395) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 963865984212058158) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 140754334580840) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 31338833174537) (lf 100062001020958) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 109956397858880) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 9002749775282748817420) (lf 130307900154029) (lf 130307900154029)) (lf 3342703))) (node (node (node (lf 2617368583) (lf 107213927071788) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 7822338313941447966760) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1130534357481406472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113039213249465437307715638) (lf 9002839861568947552294) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1225023080049508360) (lf 116561319460928) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 499739) (lf 9298113870836938735660) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 1130538757541249062) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 9003056057440805912656) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1144052854756982908) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 963869282075672628) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 7674485120582419595272) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 101716168335497) (lf 1135019264605519902) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 139646433083456) (lf 15772262603) (lf 15772262603)) (node (lf 13503516619794991923246) (lf 6051207674188580175886) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 13086752798) (lf 548883) (lf 548883)) (node (lf 15771984011) (lf 774711500119310376) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 1135017065582428232) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248886993) (lf 1153055654555844622) (lf 17248886993) (lf 17248886993))) (node (node (lf 13490004103) (lf 1135002774548742190) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759972) (lf 783720898397323308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 1130511268139532302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852597337) (lf 8560226100085774745656) (lf 7852597337) (lf 7852597337))) (node (node (lf 1482901) (lf 963880277192015939) (lf 1482901) (lf 1482901)) (node (lf 8389140541) (lf 9297978763947629002798) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 1130537660042870852) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 1153056760912593012) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 963864884028997662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1135006070466150452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047028777) (lf 1153029265873731592) (lf 7047028777) (lf 7047028777)) (lf 3391835))) (node (node (node (lf 1089541) (lf 138546787147806) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 7527082322370501181480) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 116554675683406) (lf 5436465229) (lf 5436465229)) (node (lf 8389566549) (lf 1153055655092715542) (lf 8389566549) (lf 8389566549))) (node (node (lf 11610988677) (lf 107214464090164) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 1130531059751780372) (lf 680011) (lf 680011)) (node (lf 14020088513050675347548) (lf 891820484265033796) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642887) (lf 1144026468625399884) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 918829987938271278) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1130538760359821392) (lf 1925315) (lf 1925315)) (lf 3260711)) (node (node (lf 8486322024707362447522) (lf 98960341893150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 7896125297933001785398) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 9076861008551869251592) (lf 68726792478765) (lf 68726792478765)) (lf 3260777))) (node (node (node (lf 10000375941) (lf 92369916264488) (lf 10000375941) (lf 10000375941)) (node (lf 385069) (lf 963862685005905960) (lf 385069) (lf 385069)) (node (lf 51133264076821) (lf 1130480481410842632) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041811574325428) (lf 8560226089090658467876) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11678113926) (lf 1144014369366499382) (lf 11678113926) (lf 11678113926)) (node (lf 3825655849) (lf 900814489917128748) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953151) (lf 1062958370959065158) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1220749) (lf 1144030866671910996) (lf 1220749) (lf 1220749)) (node (lf 1613893) (lf 1144009971320225838) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 140754334613612) (lf 15906709733) (lf 15906709733)) (lf 3375425)) (node (node (lf 2751766537) (lf 112155286831134) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035209) (lf 1135017065582231616) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 94564442988588) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 9371864816135868874792) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 1130484879725854732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323415) (lf 936839987864404006) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 10939531328) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 9371909854331165917228) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 1130517868027969592) (lf 8523604055) (lf 8523604055)) (node (lf 3391749) (lf 1153052360450097232) (lf 3391749) (lf 3391749))) (node (node (lf 1466531) (lf 783718697226534942) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719)) (lf 3293511)) (node (node (lf 128105521160357) (lf 6443089950) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1144030862041055296) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 112155286855710) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 9297933724652820332584) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 1135019264605536332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753327947984) (lf 891794095985967124) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 900812293645844612) (lf 819754099167117364) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1130531059349127182) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825560) (lf 1044936275599753272) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12147925125) (lf 1144024264971190339) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 95662746632238) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 138001997561926) (lf 876611) (lf 876611)) (lf 3408159)) (node (node (lf 88858040197222780681601030) (lf 810743593928343582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 100060793143350) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 9002902895471056437256) (lf 15638241481) (lf 15638241481)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 139651063988254) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 819747495453573160) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 1144031961552699470) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 7674674287159932289060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 1144013269854871604) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 9371765739143089799212) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 8560226106682844512324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237141) (lf 117660831105102) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 963865983540903982) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 138004682096728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413)) (node (node (lf 1384489) (lf 98962489376798) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 1135007169977630774) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792233005) (lf 639588118806249484) (lf 68726792233005) (lf 68726792233005)) (lf 3195245))) (node (node (node (lf 13221666949) (lf 1144006672785104936) (lf 13221666949) (lf 13221666949)) (node (lf 368681) (lf 7527172394363048755240) (lf 368681) (lf 368681)) (node (lf 64327135043605) (lf 1130494775062216712) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800663) (lf 9076734923155465437220) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435940877) (lf 109964249595968) (lf 5435940877) (lf 5435940877)) (node (lf 11511056563710617616424) (lf 7896125292435443646508) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 9076861042636729712710) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120958896734348) (lf 1135024766928781398) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734412128261) (lf 7527091336166825705524) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1130538762775740532) (lf 16443613413) (lf 16443613413)) (lf 3522881)) (node (node (lf 57727112224777) (lf 6442975262) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 963882476215304256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 1062926485121859596) (lf 139104127590573) (lf 139104127590573)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1144008874291871788) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 7896161319033439420456) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1130512367516958732) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365782) (lf 140748629147686) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 46732801122323) (lf 138549404860480) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548459) (lf 810743594733699118) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130534360702631992) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 140753058463832) (lf 3547567) (lf 3547567))) (node (node (lf 88253503491431971867082756) (lf 963862685005709342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 1044936279962468516) (lf 1144030862041055262) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 138546787385408) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 8781388847497343172622) (lf 140203773485231) (lf 140203773485231)) (lf 94568939094046)))) (node (node (node (node (lf 1204359) (lf 116553870237726) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 7379481348182792060968) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 9298113888429124780108) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 1153055654958497812) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 98966985769012) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 140754333843470) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 1153049060304551992) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47830836371475) (lf 954875276826345539) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091053) (lf 1135002771931004974) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130537660177088582) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 88859811120685952352403462) (lf 918829986595848222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1135007169977516086) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 9002947931467330224136) (lf 7449976939) (lf 7449976939)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 92369916002344) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 7896026211044618059816) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933395) (lf 9371909876321398472788) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461493) (lf 7305793448880598712356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301854223) (lf 100060793167926) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 954857684640202796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1071964470836396100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1515671) (lf 138551552344142) (lf 1515671) (lf 1515671)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181)) (lf 3522871)) (node (node (lf 57727112241189) (lf 918834384642424862) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1135007169977778230) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 9002686724887965515788) (lf 15906726093) (lf 15906726093)) (lf 3211631))) (node (node (node (lf 1543577607) (lf 819749701120606252) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 900812290893873192) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130517864806744072) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 140748494929956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 106505) (lf 5235040320) (lf 106505) (lf 106505)) (node (lf 12416622761) (lf 94564443078700) (lf 12416622761) (lf 12416622761)) (node (lf 1810637) (lf 1130531060959739942) (lf 1810637) (lf 1810637)) (node (lf 17249067261) (lf 1071971067906162768) (lf 17249067261) (lf 17249067261))) (node (node (lf 86441664369572064459407374) (lf 138551552344160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 900818886352961588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 7674476113383164837896) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 57728185999369) (lf 112155421147166) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 116553870327872) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324303) (lf 9076861010750892507148) (lf 69826438324303) (lf 69826438324303)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 107214061174830) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 963862685677174824) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130533258238197772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050110474928310) (lf 7305793459875714990136) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10182981059645083369476) (lf 139646432993344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056383) (lf 810743596881182766) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130512371275055172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 140753461166168) (lf 3260681) (lf 3260681))) (node (node (lf 125905692598437) (lf 783720896249823262) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 9371864822732938641460) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 828737104132898824) (lf 16577847527) (lf 16577847527)) (lf 3457359)) (node (node (lf 1044936279962452104) (lf 138546787385374) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827885064449117683724) (lf 7896125307828606435400) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248936173) (lf 882783598196326414) (lf 17248936173) (lf 17248936173)) (lf 107214061027358))))) (node (node (node (node (node (lf 548869) (lf 107214597963806) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 6715389554328785485864) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 7896161336625625464904) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248919785) (lf 1098956382189322254) (lf 17248919785) (lf 17248919785))) (node (node (lf 4899282953) (lf 107214061289518) (lf 4899282953) (lf 4899282953)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 891813887195267128) (lf 7986815065) (lf 7986815065))) (node (node (lf 12147925139) (lf 954873083104755784) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 819750794927980590) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 1130531062973005892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195157) (lf 9076870070726705397868) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 918828887084204062) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 954862083492184116) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 1597579) (lf 6442999838) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 9371729708147047514152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 1144026463994642508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 1107967979624792086) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 963869282075697204) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669491) (lf 9371756731943835041836) (lf 135802102669491) (lf 135802102669491)) (node (lf 761939) (lf 1130517865612050452) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 1153055657374416952) (lf 2056435) (lf 2056435))) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 918829986730311726) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1130533262801600592) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 127005875314855) (lf 1135002771930857502) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 9298059833138968330294) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 9003056017858387312648) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228003))) (node (node (node (lf 10000343173) (lf 918841537642201128) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 918826688061112360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1144031961552781398) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 891802892078989348) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9597698182) (lf 107214598307894) (lf 9597698182) (lf 9597698182)) (node (lf 35737953558581) (lf 900814488709169196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1130533258909286422) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 936857580050448454) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1515657) (lf 116561319559252) (lf 1515657) (lf 1515657)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 57728185999399) (lf 1135007169977434142) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 954873077803057216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484325) (lf 7674674273965792755724) (lf 16980484325) (lf 16980484325)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 954857684640227372) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 7896125290236420390952) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 1130537656016338952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 1153022670817132582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1204243) (lf 117653516058659) (lf 1204243) (lf 1204243)) (node (lf 1007677) (lf 9371900847131911159852) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 140754334040102) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9076843033735778336848) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 1144052852273938499) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 98962489475124) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 639585919782993928) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 128105521160359) (lf 1144026463994478622) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 963886874261880896) (lf 13758980235) (lf 13758980235)) (node (lf 13503584176538449985582) (lf 6125057700878335901710) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995164702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7822194198753371848744) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753462198504) (lf 7674584206371291693076) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11342520453) (lf 1135014320159031342) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1130512367651176462) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 9002947957855609290808) (lf 7852597305) (lf 7852597305))) (node (node (lf 1745045) (lf 963880284506996808) (lf 1745045) (lf 1745045)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1130538759554515012) (lf 827427) (lf 827427)) (lf 3211543)) (node (node (lf 8412526037914533249156) (lf 94564442800158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1144013269855109172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 7674737322161552801800) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440987))) (node (node (node (lf 872488965) (lf 138551552344094) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 810740297138339880) (lf 7449468967) (lf 7449468967)) (node (lf 5436465225) (lf 1135023662652096590) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 7674593222366639472676) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758472325) (lf 1135006073083625524) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 1130533258775068692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 8560181070686570725444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429905047) (lf 116553870327875) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 140754334384208) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 918833285130780702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 9298077847537477845046) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429645) (lf 1153055654153191432) (lf 68726792429645) (lf 68726792429645)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 107213658783784) (lf 11074117765) (lf 11074117765)) (node (lf 385065) (lf 92365419708456) (lf 385065) (lf 385065)) (node (lf 64327403610181) (lf 1130481580922486792) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 95667109314694) (lf 1144021519950659638) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 9298059827641410191404) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 140754333909014) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887647) (lf 1071965570348023878) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1810581) (lf 117654187327555) (lf 1810581) (lf 1810581)) (node (lf 46734412161093) (lf 9372080992216517935150) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645)) (lf 3408193)) (node (node (lf 7046766629) (lf 5235015710) (lf 7046766629) (lf 7046766629)) (node (lf 1044949476249747652) (lf 1144024264971190336) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484269) (lf 9002893890470824935436) (lf 16980484269) (lf 16980484269)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 107213927219244) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 954855485617061928) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1153035864956862502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14161207443) (lf 6442999872) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 1135001672419639340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 138001058037816) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 1062977062656868440) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 819747494782369822) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 7896107282434980642868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 8707601867903835865096) (lf 7986798663) (lf 7986798663)) (lf 3342663)) (node (node (lf 128104447385737) (lf 139646433083422) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 117654187327552) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 7674584203072756809742) (lf 17114718439) (lf 17114718439)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 112163272884254) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 9371720700947792756776) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 1144026463994495052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 936830092259754004) (lf 7986913395) (lf 7986913395))) (node (node (lf 1138699) (lf 819754092724666420) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130534357884059662) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 1098979471933505592) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14295408773) (lf 1144024269602144328) (lf 14295408773) (lf 14295408773)) (node (lf 1548469) (lf 954858784151830574) (lf 1548469) (lf 1548469)) (node (lf 942147) (lf 1130531063107223622) (lf 942147) (lf 942147)) (lf 3440927)) (node (node (lf 88859811120685952419553314) (lf 819750793317302302) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 954863182198341686) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241449) (lf 1153030365385375752) (lf 15638241449) (lf 15638241449)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 774711505823563816) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 7379517376979811090472) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 138546787385422) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 9002839860469435924516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080497675) (lf 1144021519816441908) (lf 2080497675) (lf 2080497675)) (node (lf 135801968320663) (lf 900814488306450476) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 140754333892628) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1153035866970128452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659209) (lf 6443089987) (lf 10134659209) (lf 10134659209)) (node (lf 17114325175) (lf 95663954706478) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 138005084799064) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 2751782949) (lf 1135006070465789982) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 1144014369366589494) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590572) (lf 1152999579327774732) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244397))) (node (node (node (lf 13221798021) (lf 1144021519011135528) (lf 13221798021) (lf 13221798021)) (node (lf 532525) (lf 900812289685913640) (lf 532525) (lf 532525)) (node (lf 102762974726248130400632900) (lf 1130504670667014152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 1153035864822644772) (lf 8523800631) (lf 8523800631))) (node (node (lf 122889) (lf 112161125400640) (lf 122889) (lf 122889)) (node (lf 101717107974313) (lf 918828888426643500) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353237) (lf 1130512369261789222) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 1153055658313941062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960965571011592206) (lf 1144031961552699459) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505150469) (lf 819754093462863924) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 3825541129) (lf 138546787123230) (lf 3825541129) (lf 3825541129)) (node (lf 1044949476249747592) (lf 112156629106752) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 1098955282677694476) (lf 139104127393965) (lf 139104127393965)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 1144021519279570988) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 954855486422417448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 1130517865075179532) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280365750) (lf 1153049059096592422) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46732801122309) (lf 138546787147840) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056381) (lf 7527082325669036064814) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1108015258624950360) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 92365419511838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 7231952413996934955016) (lf 16577798375) (lf 16577798375)) (lf 3490125)) (node (node (lf 1044928033423917192) (lf 117654187327518) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 139646433230912) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 9076536752677232869390) (lf 140203773452463) (lf 140203773452463)) (lf 94562496643102)))) (node (node (node (node (lf 1335431) (lf 116561319460894) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 783718699374067752) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 9371900864724097204300) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880275) (lf 7674584207470803320854) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 918833290969448500) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 810742496161595436) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1130494775867523092) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 9003074058645175894072) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371463) (lf 954875284275494988) (lf 47830836371463) (lf 47830836371463)) (node (lf 2072765) (lf 1144009971319963694) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 1130538759688732742) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 100617059377319) (lf 95662746484766) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 1144014369366474806) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 1153035862943596552) (lf 7449960523) (lf 7449960523)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 107213658521640) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 819747497601056808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1135023662652194900) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 7674728330355460833316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5301985295) (lf 107214598160438) (lf 5301985295) (lf 5301985295)) (node (lf 9076626847213796245654) (lf 963864884029161516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1098986069003272260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416376969) (lf 139646433083459) (lf 12416376969) (lf 12416376969)) (node (lf 581699) (lf 954858784957300782) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 3825541159) (lf 100060793061406) (lf 3825541159) (lf 3825541159)) (node (lf 110514274869385) (lf 1144014369366736950) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 7305649320498383061004) (lf 15906726061) (lf 15906726061)) (lf 3244399))) (node (node (node (lf 2617319431) (lf 94568939257900) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 9298059825442386935848) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 137997836812296) (lf 134705007206597) (lf 134705007206597)) (node (lf 65428660084791) (lf 1153049058962374692) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5435924489) (lf 13086867520) (lf 5435924489) (lf 5435924489)) (node (lf 101717040857256) (lf 1144008871808450604) (lf 101717040857256) (lf 101717040857256)) (node (lf 2072797) (lf 1130533259983028262) (lf 2072797) (lf 2072797)) (node (lf 17249059068) (lf 1098992666073038928) (lf 17249059068) (lf 17249059068))) (node (node (lf 303139) (lf 139648916504672) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 918833285130879028) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 630578720528236552) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 101716168335525) (lf 954875276826345502) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181295691) (lf 117653516173376) (lf 7181295691) (lf 7181295691)) (node (lf 61030076637231) (lf 9003083041655174840332) (lf 61030076637231) (lf 61030076637231)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 900815593925050414) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573477) (lf 9298122875837170237480) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 1130534357749841932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 882806687940509752) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1243039680132456452) (lf 139651063988288) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1130517868833275972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 140753863868504) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 810742494416699422) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 954862082686828596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047)) (lf 3375445)) (node (node (lf 1400875) (lf 139646433230878) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 9371864833728054919240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960209) (lf 936826793724870670) (lf 16040960209) (lf 16040960209)) (lf 98960543219742))))) (node (node (node (node (node (lf 155655) (lf 10939269150) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 774711499179786280) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 954873078608461896) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 140747018534926) (lf 15906709713) (lf 15906709713))) (node (node (lf 9740205152082650513412) (lf 954870335063883822) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 6715398563727063498796) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1130494775464869902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986815033) (lf 8560181064089500958776) (lf 7986815033) (lf 7986815033))) (node (node (lf 117110136283283) (lf 954873085252239432) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 7896026214343152943150) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9076897092324469669996) (lf 3277077) (lf 3277077))) (node (node (lf 6641602578041397330052) (lf 94563234840606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 963869282746941492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 882780299661443080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490135))) (node (node (node (lf 1597587) (lf 13087014942) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 810740296198815784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 140747555405846) (lf 8389566579) (lf 8389566579))) (node (node (lf 13758472331) (lf 98966986031156) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091751) (lf 819749694476828716) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 81372115566612) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 1153056756886061112) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 1144026466477916236) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 7822338317239982850094) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1130534362313244752) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 100617059360903) (lf 1144009971319816222) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 918834384776822838) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 107213658636328) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 92364211748904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 9372081014206750490710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 8560181053094384680996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95667109314694) (lf 1135007169977540662) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 7822320301741961707564) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 1130534358420930582) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 1153035867104346182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101165137297544) (lf 1135023662652096579) (lf 101165137297544) (lf 101165137297544)) (node (lf 1663171) (lf 9371909855430677545006) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 57727112241161) (lf 1144014369366392862) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 963880277192015936) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 828739303156154380) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 963864884029186092) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 918826689403387944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 1130538755527983112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 882796792335859750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675923) (lf 117658683621440) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 963864884700430380) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 1153049061915164752) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 1135006070465888308) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1152999579059339272) (lf 7986864231) (lf 7986864231)) (lf 3227975)) (node (node (lf 128104447402121) (lf 116553870327838) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 116554675683392) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538181550126) (lf 6789140487533087719438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 109964249595934) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 7895981175048344272936) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 954875276826361932) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723298000) (lf 9002839851673342902292) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13490004101) (lf 1144009973803499566) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 7895990184446622285868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 1130517865209397262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852466233) (lf 9076734934150581715000) (lf 7852466233) (lf 7852466233))) (node (node (lf 12147925125) (lf 1135017065582231619) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 900815587818078254) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 140754334285892) (lf 876647) (lf 876647)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 1135001672419213342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 900819985864589366) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 891787498916200456) (lf 15638257865) (lf 15638257865)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 139648916504606) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 7822230227550390878248) (lf 7449468943) (lf 7449468943)) (node (lf 6510223439) (lf 1144030862041055310) (lf 6510223439) (lf 6510223439)) (node (lf 7852433461) (lf 1153012775078117412) (lf 7852433461) (lf 7852433461))) (node (node (lf 13758734477) (lf 1135006070465912884) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669463) (lf 819749696624312364) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 1153030369411907652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 116561319460942) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 138004279394392) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 8486322021408760414342) (lf 98961281417246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 6051171644292049518604) (lf 68726792429613) (lf 68726792429613)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 1134999476013858856) (lf 13221601413) (lf 13221601413)) (node (lf 532527) (lf 1134999473396121640) (lf 532527) (lf 532527)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800691) (lf 8781587017975575740452) (lf 8523800691) (lf 8523800691))) (node (node (lf 1006739465) (lf 109955995140131) (lf 1006739465) (lf 1006739465)) (node (lf 3825639465) (lf 9371846803936382615596) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 140754334023716) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887615) (lf 1107994367903858758) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1548429) (lf 117660831187030) (lf 1548429) (lf 1548429)) (node (lf 42336097181701) (lf 819754092523339828) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (lf 3440961)) (node (node (lf 31338833158153) (lf 116553870213150) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 112155421147200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906480301) (lf 891789697939456012) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1135001672419401772) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 1134999473396236328) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130504670935449612) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 1044926379995103270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 945853788350218387) (lf 13087014976) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564861) (lf 1144008871808598060) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1130531062167699512) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 1071984262045827160) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 92363272028190) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 900818887963639860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 9002749773083725561864) (lf 7986798631) (lf 7986798631)) (lf 3293515)) (node (node (lf 128105521160329) (lf 963886874261880862) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710789) (lf 1135024762163740736) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 738668410120208398) (lf 16040911023) (lf 16040911023)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 5235040286) (lf 1597573) (lf 1597573)) (node (lf 7315234829) (lf 6715398561528040243240) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 140747421188116) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 878301994975412276) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 810742495222071340) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1130537656418992142) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 140749837107256) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14295670933) (lf 112155421147203) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 963865983540789294) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 88859811084653856798556166) (lf 95661806960670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 963870381587300406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638012073) (lf 936823495189987336) (lf 15638012073) (lf 15638012073)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 783718705078321192) (lf 2483134469) (lf 2483134469)) (node (lf 105015105872015) (lf 7527091329569755938856) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027423944) (lf 139646433230926) (lf 14027423944) (lf 14027423944)) (node (lf 134706483601589) (lf 9076626836764408348708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080497671) (lf 100066497396790) (lf 2080497671) (lf 2080497671)) (node (lf 7010591510958326464662) (lf 918828887084367916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 1044942872669519940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416376981) (lf 13087014990) (lf 12416376981) (lf 12416376981)) (node (lf 17114325167) (lf 1135002771931119662) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 138005219033176) (lf 7315726437) (lf 7315726437)) (lf 3424565)) (node (node (lf 31338833174565) (lf 1144013269854748702) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 963870382258569270) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429720636300764741676) (lf 9002677717688710758412) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309933))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 1105927) (lf 1105927)) (node (lf 532521) (lf 7822320299542938452008) (lf 532521) (lf 532521)) (node (lf 102762089264516544363790356) (lf 1130511267736879112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986798679) (lf 1044925280483475492) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435940873) (lf 112155286855744) (lf 5435940873) (lf 5435940873)) (node (lf 12416639157) (lf 954857684640317484) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 1130517866820010022) (lf 1810645) (lf 1810645)) (node (lf 9445881521099197104318) (lf 1044949469739286608) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399830) (lf 138549404860512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 819754094670823476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 140754334695542) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 7046897705) (lf 139646432968734) (lf 7046897705) (lf 7046897705)) (node (lf 1044949476249731208) (lf 1135019264605519936) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298226494919463764140) (lf 9003056020057410568204) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 810743601377476654) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 9298113868637915480104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 137998105247756) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280234678) (lf 9076861025044543668262) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1243022085866012676) (lf 138551552344128) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564851) (lf 810743595673223214) (lf 1564851) (lf 1564851)) (node (lf 17047478486) (lf 1130538758749208632) (lf 17047478486) (lf 17047478486)) (node (lf 3178761) (lf 140753326932056) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 1134999473395925022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 918833286473154612) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863)) (lf 3539277)) (node (node (lf 8560118005452542083208) (lf 1135024762163740702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1144052852273938496) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 7674674275065304383502) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107213926793246)))) (node (node (node (node (lf 1597575) (lf 117653516083230) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 7822203205952626606120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 963882476886474828) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 9002839852772854530070) (lf 16577880243) (lf 16577880243))) (node (node (lf 909820592747806859) (lf 918833285130903604) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407855654) (lf 7822230229749414133804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1130504671472320532) (lf 5973385289) (lf 5973385289)) (node (lf 1040507) (lf 9076861034940148318264) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 963882476215304259) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 900815588220796974) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 140754334302278) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 96218610196615) (lf 954858784151683102) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 900819986267308086) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1044909887320686600) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 900812289282998307) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 9297978760649094119464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1144030862041153620) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 882795692824231972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43432789794823) (lf 954870335600754742) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653869361651826838) (lf 94564442964012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1130517865746268182) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 140750642413636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220745) (lf 139651063988302) (lf 1220745) (lf 1220745)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117)) (lf 3277113)) (node (node (lf 2751782921) (lf 954863182198259742) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035271) (lf 9372080996614564446262) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 7674584201973245181964) (lf 139104127639757) (lf 139104127639757)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 107213926957100) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 9371846801737359360040) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 1130531058946473992) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 9076861023945032040484) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 663565) (lf 116559171977280) (lf 663565) (lf 663565)) (node (lf 516157) (lf 7896161321232462676012) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1107999865461997648) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 139646433230915) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 98961281515572) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 92919941079177) (lf 963882476215304222) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 6443089984) (lf 5302214667) (lf 5302214667)) (node (lf 69826438094895) (lf 1153055654421626892) (lf 69826438094895) (lf 69826438094895)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 900827139535339566) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 1134999473396383784) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 1130537656284774412) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 8560172056890246201400) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220755) (lf 918844288233209928) (lf 1220755) (lf 1220755)) (node (lf 2056371) (lf 819750793988456494) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 107758045659163) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 140753998102616) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 819749693805658142) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 98962489589812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9002839845076273135624) (lf 16040911015) (lf 16040911015)) (lf 3391829)) (node (node (lf 90068884478223274941366282) (lf 1144052852273938462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 963880277192065096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936169) (lf 9002947934765865107470) (lf 17248936169) (lf 17248936169)) (lf 107214463729694))))))
set_option maxRecDepth 524288 in
private def p29710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c403483c91c7a0cf47268ff688d70a5414b846a9c9b393481f41afa08a38cc8218093008a38340248e3d002a01a419e8e4908e206bc7168571037a3f7a0d7c579035e166414a8535207d410e0349042a0970d142bb83c307113b960b38f5288d738b40b38ee488cf119c258846a9f8301ac7e0437186860dc2824d0010701411e17e823ca0870cf40d981e71c5a057c2b8829720860662822c1391c39410e39787490eda0e042388e48a08315e40f390258792409281fc03d089e039c1ad81230eae1c2e3e8870a8a1b1434283903d852e066280cc343009e40627e0d0092002057c7e045b78b3616da81dc0e7024540e606a8deca06f0cf414e8fef20264006800876a8eb31d643e986f9010d4066207836e9b7f036c6df802f203110362068403098540d623f84c2a0670504043802f1c1940c611480c6a05f035406d8ded1f8636fa80cc14b1c1939362a090191c9940b602f90088567186c18142b185620acc181502b8fa61e8c28b502982ce06ba813c577077640962a78598a0471dac2f187910f8140860af805d1f8315bc7e0501f845a178a80ec2ad035d406e19d803306b540663028e54a02f08241814fb39f661d6280ac033091d404e0af857103313e262bc8f88a0231f643ca84fca01f166c2f0500d8456065a805c76b2002065a804c33d0ada11bc1c050078ec61f44802c6f7010d400e7aa8764a0031e443964fff897210427fec40f016112de1168196891f0cec2a2844d06b5123624684b7091d3dbe03f8f6e9ff710f42454ff98c2e15642994ff7827e38327fac44f06b51d4e1a187529fe70a747f04ff19fba1da27f7c56d08f20e027f6c7ad010e3fae3c886fc857f1604039838a857b0af417b82be9fd3010c7e54fe78a9a16627d0c15d1f413f9632082610c893f860af8fe09fc7057c0e181971f6a021a7f0c56500ce06627efc15f01ce0a5c0cc81230e563f763df870e852701e41c4428f85260bc41474f5380fe3d4a7edc10d09ae11927eccaa316ce0c4454b4aa386160c1c1848aa28dab12d425783350da9192e0b2804d030d1916325851d0c893f5e316862f17d13f562ae818e9fa7185c32142a98c2e156432142a585520a94181421986660ada0bac15d006e08640ba4fd18c2e3f227e7c11705193f3604b80c29f97025c05840eb81d6025c014467b8d461a8436e46778cee148c33d41b182ce160c0d847478fde0bb43aa87468e731f3439c4fc98af61b2433a4fc78cea19cc15a84889f8b10fc3114fc3812e0312101c169040600a27e0c29903313efe00e85329f7b15c41bfc33d06fd3eee19e806b07013ee612e83029f6f059c2bf85329f6b032c37b471d8e3a3ece3e986f89f63032c3d347e38ec61f4437b477d8fc61f943be4faf8c5632c27d6c4550fb61e063e687808faf14cc352861d09851bb63eb86ed0f2a13fa3e5c7db0d2e1bbe37787ca9f570c2c3564fa989961aaa1acc33b06b10dee19e837a9f4f1f443b14fa582ba05d2356c69d0d59186635286189f470cec29d83a706b1186630c84c29f4309b429e803b02ed3e7e31e86ba9f3b0f6c26483f89f371a8c27a866f0da93e660a4832d018205627cbc6390c6614ca7cac3110b661ac21ffc79b0f3a1d421fdc3fb094e0ffa7c9c47d1e9a1c5235ec4d90d793e4635086bb0d7a185c2a985328dcb0594023855b050607a40c6401b8042006c06246e3801a1b943714f8f8a021b147c6cf170f253e2e19b86d89f13059c15581e5035d1c2629e81748dd30cd4369445d8dd21c2222dc45b08ba130a772c579035d027604e823301853b7e13283029d1f097415c4e8b9dbe3a2474586851d1d3b7e76f8ed70d123b9276fc6910d0e3b7a39ecf810e791b6635186d88e7f1efc39f4f878686059402a80289f0b10f426147058fa61c123dcc7d10f713e0e2ae805506dd1d7e3c8875e9f031f4c38e4f7f8c2e19e27bec3bf1ef715dc7bb4f4f89860bd40a947119e9e1c427bcc345070d3dde1a283889edf0d147b74f7589ce13c456d4f699ed21c427b9c5d904853dc621087eb8de21c5a37ac6f50e211aae34e86aa8ef71fac3bd4f6f8b0a0e227b6c583035d3dae0b381b09ed31f943c94f6789a6118a7b2c34507193d8e1a28f618b0a0e327afc1670b0a06c27aec6db17e53d6e21e84688ef31f943bc47078f7e1c1a3dac7c70f693d6630b86409eaf1a8435e4f558fa61d627a9c585035d1e0e3f287828de31bc43bd46f58dea1e4c2804f519e3e1e527a7c7e50fa91e1e3ce87869e9b1bbc3c24f4b8ebe1e4439146d38d461b4a7a4c7590fa61ea27a3c62d061e1aba39bc7370f9a1f6a399c7e30fca1cca7a2c201047d3d0e2bd86749e833c5c3ea4f3f85820bf41234f3d82d205ac1814f3b8402089279cc6a10636175435f4f3780da024c00880c49e6b01d40624f339e460ce2798c1790626087a39ac7d90e693cbe1a3834909853cb624a843908b13cae21c847c9e5309e47924f2784ba3c96100831306053c8e78f874c8f43096c15047538ab20dc2065c7d10e490326064801901951bce37987528dc31b843d085168fd71f143f54f21887a119278fc7d90fad3c763a58f1b8fca1c4278cc7ed0e331e7438c4f178fca1f8a78ac31304413c4e28b87a70fa21e82788c7e30fca1d2a787c4e30a013c360a484e7064a055a282c3e30821140e28284a30a05) (ReplayFast.packedGroup 6 0x3f8a3dfc5371c390e262b483888f4b01ac817479d86863d4a3cdc05d20191436033850c8f230d0c7fc478f80d640da384c33d1fdd11ae035846a82bb0574384478d8d3a3e523c5c6a11f3d1e262148f9c82b305240ac46b38d3a1aca0b9c15d02e505de0ae817686af0cec1ab415b8292056a0abc14902ad05560a481548337057c0cd419382be064a1c0c33d0701065e0af8196832b057c0ca46c78d3e1b1a361c69f0d851dd634e8f468d5f1a74357437d867a0df2358c69d0d611b1634f86c48eab0eac727473b8eaa1cea3b9c79d0f351d263ce87748dff1d2437f43e18f220f823b5c7910ed51dc63e287728e031f1438046eb8fb21baa373c7d90dcd01063ec80408edf1f643b847318fca1cc23a2c7bf0f9107fe3e981fe8dbf1f4436f45178f4a145a256c78d09591d0e3c784ac8e631e2425646eb8f1612b21f0c76f07c10bb63a282ec8dcf1d0c17641ff8e6207fa020c6eb00810036373800c8dbf1b7c0064fd18ae201ac20d837e9f9301948244fc580d6404a15fc345057d3ef61d0902c85270d141494fa182ca3f527cdc6a51f8905d62a181749f3301ac7de46bd8d421af27c7c4f11f3107460e88fa0813b01dc04e46238d4a188a368c6a30da11b5e35186d6835b059c0d641ab82ce06aa1f4c34707d1063e0b2818e831b05940c6418982ca06220c5c16503150db61a1836c86e70d0c1b945a58d4e169235dc6a10d751ae635086b88d6f1a8435b438b868a0e2a133c16b04cd111e1a48446830f05940c346bf8d421afa1b7c34306dd0dae1a1836a9bdb01ec6f64f898b0240e27c1c07b1f113db619a8f9a9ec30d0c7c14f3989b23ce27afc06500d637927a9c40906dd3c9e17e82f90571089e21e84868447088c17982269cab0ef47bb47af87561eba729c5811eed0e1e039834508da0e1a728c0731eed393e01e87ae9c9315f47bb4e438aaa4062719c3331e4d38b603881e31b7d1cbe3a4872e9c3b075c2c6438d838a0e32151c2a3060538367d8858c835f38cc0a281ae9bdb059c15a8f6c9b7f059c7c74d6988aa1f363ca877f8fb21dfa3d7c33b0a763fd23b1c033010d1c9619e90588dfb114c1adc33b06b506660af8198871b057c2b2903c8713057c8248231201506be6b481af1c920e3423687251c8638cc1c486fd1c3a12147b046fd835e076423687251c863d4c71687cd076e40cc0d7856502be076437e87910e5a3f840cb8ff3052a08b47298e4f0d1639447e88e54871338cc6b48e49071a11b43928e43035e16240fa83891c3a12147b081ae871306bc1db81d900b60e240d78f6108da1c94721807f035e07641db86ff0e921d8c7af82290f861ebc2c281af0d16394472a86171f9219d472786c10ac21784284858c8ec7416c0d746fb80b6392c37d903a8e4b06bc1db833d0ac6017c3b18380871b35a47248dbf1c6638341c6470f82ce415a1c6c7cd035e0edc0ec8f531c5a0e343878724871b06bc2b2834503b237b482a838c9ea706bc0b38f5320b70ab47b0c6851ca538366df8345035e162470681f49c9700bc0434e0d80fe3d826dfc1af1ad239241db81d90b12390c1ea856300be38cc7258e2d03ea057c52c847108de387472982af20b6383401780870dfe1bf43a487910f5e1cb40cb822d1c9e15ec6df4e4b80be06bc2b183b703b2416c706802f010e1d8c37f90090e92394c3d78e4aa0b7017c0d78563067a0edc09b87631c3a416623883809c6706bc72486911c6541562c2857d1c5a393c25bc15f096d37b60d7807f00f238b482a8dec8f9b017482c81671c591e1623d84ad0f0a1f343c6505980ba016c7168e1d20af0aac7a950558aca403280ec53b0ac21632808c45720221dfa7c7c5832039392e2c182ad1b7f3dfc2c685391ca11d8e0d783a303b21d8c387c7d10dee0e266df8086835f392c3878577068a06bc1c78f8f071235a281ac4812069410e1a29042a0730d1403e848507153e3e3878f8f00f240e23d1c5e30a2e1eec3e987a29fbf019c7ef505389a611921c4c0730711410e1c783889fef07c42cc4f8f8e1e06bc1c78f7b1c9538f62728f8e8f8f166c2f147b38fa61eca387ce43035e392c7fb8e4907420e4c8218d691c7a38b40f7902502be01ac2b885730aea04f40a18e4f1ca63874706846f01ce0a74091870f0f7e1cac116819a8f7b1f1c3de504b842e15041fb85b6a08b00840664ff79c8606bc7248e33209638b41d08d69208a06f42b8806b08e23f7c7fb50518bc61cbc3a487c2a0973924821c1af1c960e841c98d69208238f23a0c7e50e820bb237dc70f0f7e1bea726c38f012506be0d78e4d00f237b4039904a9c9b06bc7259043028a3932827c0e7089e00f407d4e4d9c9639340d7500d82be06fc806504d8c2e19ca726d04302763934716904300ae38746b48e430ae20cf4724847107021d8c3e886f70282383401781bf010d412e06a8d68a087390c821807100de015c71685711c66387419e8e4908e20e043b587910e5a06f4235502f88e240ba824c569083e0dfa821ce43208601ec09581291c5a38cc6b481c31c923f0472985750cf2185c3478e50a05f0cf48174e4d9c9a35a2821ce1d1ad238cc721833d00ae39242388e4d1c5a40be0e18571209211aa726c077207111ae14b9012835f392c8178d69209640bc6b48e4b028a04e47198e43035e024470e846b1c92)) (q (ReplayFast.packedGroup 6 0x1ea42c6417380d615c425b40e5889e0d6a01ac1391c5200d46ed804301ca382403081731da601cc6f98f01078636bc3e880931cee11b40d981ef04563a7c14b81930e563f7481d8fe082e738a40728e09006a376c0218ef502e608cc73b80711b5e024c78081e31be108ce2388061008608ac2b882331e020e1c3b6872f207237aa1c3c47107020e1c1c984519dd23b0c2a7879c846715c41cf81c11c3a0e020b9c38f1c5211c4704806102e63c042b183810eca3d541198ee9078e3b0c3aa8fe08467036470441739c120f2c06c8ee881cb00d46ed80431c523bd403680e501260e3c0b98e7700ce08cc76984710ae20e043b2876d1eaa1cbc81c8e9f028638647e68229032e06d48328e5f1e021b941e48f07201a3b0a119c38f077a0f0c7618f01038237d20b9c06d006a376c02180e5012e059c0b98ed3068a16147728029035a0ccc1318145057505ce03680e50fca3c1401a8ddb0086024c1c780971c523bd46a4806908e215a41c087650ed63d543d681731e020f2483085791d86397c0d68549007e0d6411983eb01620c64110417380da16248328f9f0c1e416c76140e5806a376c7148ef501ca05cc73b81e303ce41a20b9c38f20da397c0d981731da60ef41e18ec31e0215947a3417380ce06cc04b806d08e215c41c0876d0e5e3782072cef5006a376c6f5806d008606cc04b8e290d223c0478481e71cee019c14b81730e561cb47ee876b0bfe3c142b580e50c163ba41c38f771da50e1e23883990701039629285270aee00a476980e508e2048a0b9d031032500d67148ef501a23824801906703663d2c7618049028a04fc74f8e1901ce00d47be83871cbe09b40b987210e0e03ec224845106e215647834387827e38640a28e9f0366077c0f68e771e0215947b18fdf070e3b4a7bec21320d53d2e833806d00723df47a582131cbe41b60f481ed20d341a474f4f4b8366051409f8e9f1c32113c7a5906b9cbe07b4834c6911e013d2e2a48fa51e960d6a833c06d0142024c02480471d86397c11182131efa28240e48dea9efb0e941d583931dd23df4780500381a238240368e291dea0244801506583ae073474f8e5f0dca418e3458f06a0070e3c06f8ee90782416c1e5813f1da63b0c7808e1900d211c401c856320061eba830c5790aa2417e81481ad031a38cc0c5505d8aba063282dc049078e024a82cc55d0315415e0238186a03301cc7bd4fe1827e38627becf7d1da53ec616182bd052e28ea7b1c571028a04e409f8e9f1c523f8c70c4f47807e14f42c687a91eaa3e041ac8fa507d608347f44e319f4a0d6410690189beb15947cf87a90f4e3d540658ef50eaa38640a181351d3e0e347144df39dea05146f8c6911d3d37be2b28fb09bd7051474f4de98aca071c0cb4de780ba071c7254de58ae201ac11684191e8d378e2b8806b0196378681881968fcb08e43f247d39fc23d4a283cde500e238c42838f631bd5141e7188de50fa60e3c0488def0a0e37cc2b481391bc601a423887250ed23f74038813f028a37846f3903b052a0a6c81485831be9141e6f78091067a01c41c7857f20520a5409f81391bc2378c034847120763f743b487250a0e158c81f8df1079237a2392c0690e49415627f90498dd61e52820c25d051140f61328f9aa06f0824299502d845e178a7afc45f06e537967188def1c6204e46f18de50fa640dc6f585711ebe0e3c23883810eda1cbc8169039837a11aa81bc38f07860ef46f78df11bd215940e08f9f0f523d543aa813f1bc140ce224803d06b53e8e1f88fa2a05f0cd4181502d828a379a812c57d1ec90e36033838c9c77018c71d4fb19f623f1a80cc3eb0161041e08380ee9ea700e47a950138a8a0d6a7f8c19920020e02720c22b032d36f62ba85988fa73de472087d3008604e46de8e311bc637bc6f5847100d204fc0a28de11b5e379c6f282970ae240ec7f88380a01b00f42474dbd9c6237c46de8dee9fc711c47ef4f9d889e3f52720c1af1c62403403987d11f3938c606c81ae9b732ccc08f8b049b5f079c038809297f715d482647d39c6204e40d78e410fa636bc6f48de31bde0fcc6dc8deb08e22fec09f8de1089e3f8c6025003a0060e026dcc0730fa236e46f84fe389a6391e23184bd082539063ec80730fa2390471f83a71cad38c609c87d31bc637bc6de8df11ff237ac238813f028a37846f390411bca15c40de8fde9b7b05143488de69b730afc3428df48fa71f4c09c81af1b7a106c6dc8bfe9b7b38c47fc8dbd035d38c60a28f790fa604e40d78fe30836391c72286911c613f8e5ff8dbd1b73034c6dc84711b811d4e22f87529ef301cc7bc47d3835e1f4c7f18ff9201b37ac1cc8dee9ff301cc3e84fe39ff201cc7f1500b8aea40927fcc7d30fa23f8e0d78dbd0732034c6e04dbd81a636f23e9c1af1fc601cc3e94ff587ca027a79fc3331e7d3fbe17e82c09fc706bc7bc87d29fc33d247cf4fb19f623e7a720c3b1074a39027eacf9f0a7600f43d48f5506b53f462b1837e9f8f018c1158565032d3e7e29d858c9f3b37bc1d88df09f2b40047e24f5387e63e8a7a3ce1d1f31393e19982b89c773f442b8822b1c391f4e3e98e450736395a70ec76d0e5e065a3f2c57f03591f663ec8e45072238fa3ecc3a5073238ea3e9c3b10732391a1c5c58507151f462bb838a8f93160c7e347c580ba) (ReplayFast.packedGroup 6 0x15946f4858d0452142c09d8e2901ce1b8c04a80cc88bf3c0477a81411be10efe0638e5f1e0200d46d58375077e00ac019802f005a3b0c70c8ddb0aba117c1b88f0908120f521dfc0351b563c041d18563070e1bdc7d3908f1e02158c01a8dab07460e1c37b8fa7070211b4065900320f638a41df8e771f8a37a414a82290a7b01d48228130877f031c72f802703ba3a7c7048f00870f400c01a80871b55031e013907b006a05b4063807703e9031e01a8dab0f4a00d40b6802720f6016404b81f50472031a11dc53d0b19009e02c907b0bce168c11d80351b56009c72f80310fca39dc02e900320ca3ba41df83b91e023b0c77a83871c321ebc1148de90e4e036c7aa8f811bb6012c83047afa0f6179c03c80351b56031c04b87a581b6376a2f3ced300b241ec11d80351b56009c72f80310fca39dc02e9003200a016483d87e51cee15c401a8dab00ba400c83b423ba0f6016401a8dab071e168c76983a304763c022d1c0791c9108ee02c80351b560e74844402780b200d46d59075004e0e3c7248ed307460e748448f00804f08ec70c90811e0e00d46d5805920f61f9473b805d004e3b4c83a8e490b46423478045a3a00600d46d583bb1d863bd40198759091d08ee02c823b1d863c1401a8dab00b241ec3f28e7700ba400c77a8387805e392c7d987ae847741d40138ed300b2392402a855d077606347808ef50d163c1c14180ed9c123a7a013d07500b241ec3f28e77006a36ac1c38f010aa2179c70c802f0f4a009c076828304fe3c1c11d818b0b461bf476183431f0e080c04b82248b4700d46d5802f00ba400c3ac423b806a36ac017900320f6004402a823b1d8503b601a8dab0bce386401783871e0215441ba907500b241ec3f28e772006063400880551d8603b4783823ba0e21bf2076c0590ae600d47f38601079d009e3d280351b56179c70c802f070e3c042a880590ae641ec3f28e770ae241d40b2805d20063524009818d04f20a0c13f8027212638a2013c027004203b431185330b460c0c11d80cc8f4b00d46d585e71c3200bc02c907b0fca39dc2b890751d3e1f14114904500b241ec3f28e770ae200d46d5805d0bce38640179003010e1bdc7d3838108da032c7e282950f4a41d409846fd88a6404a2f3c3871e02014484085e71e0e1bf474f4ff188da0a547f846fd8d1e3bd21c3c6fd1c3242041c346fda0d6016483d87e51cee15c401a8dab00ba400c01780870df21bdc7f580cb0f5a065c11486fd05063c1c29c858c8dfb00d46d5802f1eaa1bf483a907b031a0044063506b80b241ec3f28e770ae241d401a8dab00ba400c74f87a520d6386401780870f8a1bdc11480cb1f4e3f141c0829508da42440108130a123030c83d506ba10241aa83ac05920f61f9473b80791da615c401a8dab00ba400c03a8e291c623c041d190910e5a41d2849c0870dee3e9c84750918ed6423e3928ef48f4b016483d87e51cee38a401a8dab1d3e1e9477a47e580ee1f92846c68b1de9422e026818a88a3157422850898c023ba2718ce3100b1421e02885e6a10b186c1335083835a38cc81446fd8a6a15742ad86fd1d854206028855b050e06321b6c04f06d941ae3468f06806f14f401b4f098aba01541b94f059e0238c62ff8f089c131a4477a451b8a52146c323470f83ba1c3a02cc05920d6376a228c05506e101662288f01006a36ac02c83b71de901668409003006a36ac8418e0900b2021c8418e091c623b4c78284511e02158480186f71fd61ee43d68f9f0b1a3b0c2848535205a41fc20e8ee8a10738c476980791f8542067188ed308a200d46d580310066397c761855d0c1e41fe1dc879c9c6300d46d5805f1e0a11447808561200638c4015804f1d863fb629d8fed0b1938c601a8dab00be3c148018e311c123f243b686ff010e114430784511e0200d46d58031006600bc72f8ec31c321574204837308bf117c1c34e31812e00d46d5805f1e0a114478085612006052c70c8e4b0dee41dc73b80770189114601a8dab01c23ba406d8ddb20fa3b0c019907b077e3b4c22890031c6201340258e5f1c32152483f80e51de941fe01a8dab0066114402f87589c6300d46d580e11dd2036c6ed907d1d8600cc83d83bf1da6114402f90031c62021a830c54906b23e941f5820d1f9538c601a8dab01c23ba406d8ddb20fa3b0c019907b077e3b4c228805f012e400c7828d490df21bdc7aa8f81019612dc73b807720c2397c2a48e30a0fb153c1e2879c8ea7014c3a9479d809e1e72830c1e120c141a62a79068896f15ac25b507b806a36ac06a8e088bcf07ac2a885e5850206322a3c26f0a8d143e2f2850f0bcd01f603e8f7aa0f315241ac43bf8aee0efa2a3c54702ed41de0659075832e08a406443e387c61692839c25d057541c66f18756a0df01d46f14451806a36ac2288397009e3b0a836c075018541ae01a80db1b550efe1df82928dfb1bf4783506987760dba833c5850359114601a8dab071e0e741cb8450a00700d46d581d920ca3c048018ee8a0cb00d40708daaa0c70e6c2c6505b86b240c67a4858ca01b01b404b8de2a007182c7844037806e084c7d24fe1807a09b40bb4f7d80ce0a5c0cc4f638ab606327a5c25d06660aea7a3c4af0915387628c818a9beb0c4c79d4df382223c826f5c12701dd37862a8818a870f418c77a42339f02))) (q (q (ReplayFast.packedGroup 6 0x45ac12b825515022bbc8adc59722b530fe2d38bf506163c7c71886ad0d6230fc31284d122d945ae161833904ae0c848b58a80a2db459c612516b85aa2ef28b4c11f09da055a8b3c35d0222119a8b2cbf522c7095c127825515022d2c577817904023c528b0c17f0a65457e0a58288a2bb042c18a8152a2b702448acc17903f5455e189818322ab080411051538bd617bc299515184ae2a0271ec69f1c7944be1ca912ea25b15c4896510b8aca442a867c4e3219d14b61a3852c838701740e150f1874243c284bc4c7212d418e2b190628fa70e9c3e94def874e37ba1b5c55906d53cae2708f2aa1470cd4851514f887a42b286dc42921b53b4e2798ed29e830c547a04de7876e379a072c03d01c939060318e4083ff05840ff43e1867e0f82361c4f30d850dc61958370a22301cc8885079807e41e201ac06b006941de2679076a29b0eb480a46fd807a1bf27e3c1c11f8d1c2603487088f8f107c2b4822f0f8d44c62ab91309ebf15647af505980aa416285dc4dd2175031e0f680c6871701fc1c54fa180aa3e828a5c3311e363c5c27986c302ae193408c848aa29304540a946c386621b0a6edc317022218f41464219833a08621b8c4eb1bb50dae1b584db06e1451e2798f1b1e2e055c14d86c2a28b139427f514384020c6410f822101560294014819f03e607c42fc806d048145068a085330d4a09847925141834217bc7a2513f82160b6c14782890c36097c29985ef1e0111f62738499023e11f478684a5218944f663b84c29f273e4c0ab513b89fe3e343614f2b89263caa2f3c3330bcd44e617e82f102f20882780c23f0486025c7804e49862639241455137861638c289ac5cf044944ce19b85f10da504161448105040544c6026821d031d44be019853b0ac6021c37c86f71eaa3e9c1ad849521f137a602e8de8a2230f048884f5f80a63d7a80cc3c9203144b639290011ef9383670681969f3b0eac7ce438980d60e22895c03f0a923e92894c0771f853efe00f8fbe9fc315247f051278aaa41fa892c53b224715942c651218fda411288fc3eb223b14ec1ac511b877244662038f60a22f01342ab821d031544561e680929b7308c420f8db91339444e2298b30a223010c049510f85021192886c4f302b1442e29b81c70b19442678e8338a0cf01fc83351079b7e122a882c2b7037a0a5c50b5103880e0892076c47101d944064d080bd13d13de62458f78a1e7155402483c721e543fe2b18f9ea1fb04b40a350fb858a0ce2294c5290bad00de0e68036a1f3017c1c050f78b3e3eda87ac343068a0f4a879c40706dd43c602f81cf010d070e0e180868467150c0e68563073e08cc0ba47b78f6e1d7c1ac50ef89ce431a876c05b207543ae2bc81aca1d30c9419c478b89aa0c5c3c550e7833a0b640fc50e582220b6c0a350e38b76171c29950e18e721d3a866c16902ce08f21b0c43506c20f5a282c4350b96136421e835d219a11842828f96a1bf10f423150dd840e090a86dc4c9212143662e285b90a65435e31a863b0a6543562728d491f1a13fa869c5230a32191a868c19d043207e417e85ff047d35261958d48a19f02ec21781591ed2140a866c58f07060f321b8c5590ea60dc4865c0ad02a5432625e84b90915431e0ac90c59ed213fa861c4e509ce275a860c3a9074e369a760ceb51b160ed476050bf833a090285ec1a3057942ee18e86baa127137484950b982160a3a85bc55b031d09160cf81f08483091417c8240a16b172c20850b388721cc2858c19d057942be2f890aa8a5b00a429683e8a14719bc8514b51859a0b245a850ad821a118a793c19d1e4e08fa782c2cd1e0942ae19b86d6981318b43178c088357160c0d550a989961dd2853c0ff214b111407750a3825a0aea850c33109e61b1284fc55703151d1e34f865504b61d1c3614e098d2e38243614f7381663dca84ec5570311426e263849d09f542662ad85570d7d35262728d48a12f127422c509582de09d2849c31d1ead1e36268878c8eef1bcc3bb509187b60ff2847c1a7043142362e485bd0a6542261938fb389d63eca83dc3270d8541de18786310d5d41d612f82888efb10e424a865308b21df4361507184020cdc121478184ba0a321f6c7310f020fb422a506b9e461aba832c55506e141863268119057941162798daa82b70ca4276811f0cb2056c15087158e721c52821c55906dd404e2f88337047e01dc12150059e2e1b12801c44101dd3fe678f86ae9f67194c3614f878aae06327a0c10b05193c1e21e84889e0b18bc34b4f0180ee00a277ac7df0ee613ea3f5c7eb08453ba624c85029da70cc43618f1902b13b0e2ef86c49d3f1f9c73bcf1f0ee9397e362877b0845392e1488e4985fa0882718c4cf0c561aba714cf410d5d386634b8e098dde1fa26f8c78108a9376e33086c29b570cac6a4c6550d851e1e3c387ec8fc7160472847498e921f7a3d7c7dd0ee20ff23d2c1190c9a0aea2f3c19d0479117e3788420877f15440c4438786660a8c12340ed80ba0e842b880870fc60e02063c551012b011c0c5405987863fe2013ce31004d00d62b88196804f00d46d58f01018e397c013805b00ba017c7148e771da61c3c07640279e020efc769845f1c32031c72f80590afa41ec03c9043006a36ac01783871fd61eb437b80cb0df2009c8018ef50d223a7c0ee8e7702be) (ReplayFast.packedGroup 6 0x4b45fd813921cd45ee8bd87eea373473c55751b79dca12328a3c12b070a123278ec8c5232603f44b0833304ba0c5435185f10606081c78e8219217e04a40624f1d84ba3d0418a810b0512156c8cc8017031503f64628f1c81f3461461b400381fa000c07c513f8d86417e78c81568f4b1b0c3d2815694cf12c425e841692c30954577495d84020cdc2f891330c3a160c7a248c592ba0c4c8c982570216231412e83331c663d0414486a50d4e156c0b28179109a14cc8a981a91e892316085832704020c4c185896102f23cc48db90b904420a2405587d50fc2154c2de816b05ee1bcc89f8339118a451c41349618626042c8d7830b147a299c268897520be1abc4b0862505ee3d0282fc32723a52586189810b235e299c268884b0d621abc2d3862522ae3d0417f826112c13dce8508f73221925868db884d23b2454c2d3905e92bb464c189810b237225744b0825722c62a042de85c902f2450417b8288a3730c4c08591af06161a8c19b85f12372417c79e85a70b7a17248d2825723b21f8437983392382450416488c4a3b31ac48db84d114cd475e08591aea327468c8c9825d0626042c144817914414756268906aa327464c8d151cfa08a26328cac4f32329466e2ec860ea327466c8c9830b049e2d2c58489a3239e474e3ea87e123a3451c8bd51cf82160c2c8db8a20a39b01b404951b7862605e48db51c78b1207e28d7c0af235d464e8d186a9238e466c8c951cb885a0ddc2105193849e2c244d1919306160b2419c874b0e9a3c6c78f8159226e472c59e51b785120a3c89c8625236d472e3a68f1f094613b43578b4322ff18947edc43d1fb545ae19681589e4b097c7924c3f8302043c14747498f1a1d248bf48a789b62f521fec1132195056e8b583fd02b62afc4538c3f0b8d466612e831502163d04144855b2352062c7c5804d238930fe8c091b0914f45ac0ad88a7187e2e6455f8bdf04962c644e980bb09e20ca40ac87130ede45fc5ea83150216136c0a991b1086a165c048919922ed470e8d88abe82b70ff44538c3f02b646e48e3517581720cb48ba415ba2d60ff44538c3f17be2e648ad8a4d0d460b2c4e980bb233a0cdc2f891c31f1613d47928bed04b2056a8b5c3fd114e45ac8d1915b1441470616891c0a3930d7486f515f8626086c8af51c786260cd412e86a302163d04181828902f2060c10d815309ae1904291866705720aec03d81aca37b1904146505fa2ae417a8b5d1bd187e0ff445391c71e3b09548d2830b155e2b6c4c682c909e20ce478e916aa38f17c419b8313040241c48e190131f163f0c08591c5895e054a8e1c2011e8a160c8ad861ca3830b2451e51bf8c4a1a5a8decc3f07fa229c8dc8f292303165c8c051bb862a3f3a8dcc25d066e1a8c792516b931a45ac56d51b78b4e1ab28bfc4d10b6645fa8dac4531fa946ce7e18f30a3570c8c19289a2a3430bf417990368c470984311516785160a34028818aa0bf08041898f45048637d41108167012e01dc0bc818120be3c942928f7f84be00a23f5c3131e4a3cf4130853287fb229c61f87eb23420ff42e3cabf04962c621fecabf06220ff42d391b30b76171c21a8f7f0c0a46aa7bfc5f1086a23ac47790ab226618445ef84df09ea274c8c3858f01762fb45cc8f7f023e459c0aa8be70e2618ac2678f1f0d6546ce1fe85a7157e2f5426880a30f1a1f743b8909117bd0ff62f88abf07fa2f5421a91770c1e164c2c78337157e0c4447786a3062a136c16b810b173218740a982fd015a274c81b8de106520a4430b86371f162f9c5ef84df1c6202ec3ea8f1b02b10ff618884d10b66028c35887dd0ee20ff48bb91b184a629321fec42707fa0f6c5ef51af89b6054a8d6d1170521461e3369186a357136c18a810b028a054c8ccc40f07ad187611f9199048511fe3518f8b0986160430e847f0cf146a619b86a30cda199c81b51a782160a4281bcf3d206e0c0a8d2c3250642270a8d1c24f15230954548519b8646466a8d0c8a705b630fc45387eb1e5145ae192916aa33301dc8144f2984ae095450847eba3323ca43f5918b20e246823f5c5cf17aa2f7c21583db0bb217c458c80bd13a63e3c27887ea9e53466479491a1963209348c6519f82f207d28cecb19049a29328cdc321161146668cc918b05b641c4510518b8d46032419b82012316404c7e151998be246428cbc2610605465605c8158a327464c59a80bb1345464e05c80bd13d5464616d8a209e530c4c351833704023ca4110518f809e0dca510c257049e28828c6c2db1499462e10083131e52087a8c4c35d0821461605d84f102b109e613c8302a307045c0a951658bea14ca453cc3f17162d9445391790b4e0c2c2e78b7709a21ac43f086f322ca0cdc2f88f45230646128c3c6670a65229e5b28b8b187e45948bc85f1066e0c2c1008f45230646143a68f1f1c622e14453917316ed229e10088a71156134435786250632135c79d80ab1e02052c2208464a3070b441649182a30b0ce4190825723072d5c0ce8a30a303067404881f8a2ff028c848c42b2121081610283e2a2fb0c84799517b8de60ce28bcc255154145de2f885970c1d45d62768158a2df136c8b75173863202bc11251718be60f8a8b7c319015e05040a9516d863202bc79d516b817605628b2c24f15f530fe5c68c4917ea0c2c8b28c3f0e9a)) (q (ReplayFast.packedGroup 6 0x46a48e747498e92458a39dc73b0f9d1d2679e82fd23fe0c548f1810501fa042c55f8f370be2404c1218bdf1f861d2445381528cf3160c33c4f3da2c647fc79b83150d463cf48f19017020a03f47a0810b157e23bc5cc89d323be0c448f9863717ce38c48fcd1f917bd47ce2f883150c8214cc42591f323ed480e32a920181763b4a8bdd17b0d8941ae8358338a3ff478c19b8f369ff33fe438951fd82d2059c11f51fb840e03128fcc71123d147de18a884b022e422a894c243225208fa866c0c5219947d614491df031547ce2c881a1048207e48f8c06d1f8547be0d08240a02f1a9c80b51a984ba067410c82b90266477c8d451ed887a134c1ae8460a3d7479403d823ca3d30ca48c251978d4a465a8f3c04b009a0a3a8f2c243047a15fc8144f8589a63e128f1c1050b8d478631386e087fb136c18a83fca3b71e1c23d4113862a044c8ed508ba3be422c14447a589e60cc478d8f170f49457626e915ca3bf0a242ad828ca3771dbc3bf83f9095611528d1c25d2375171e8d185c6a2c3045c8dd828f04c245828b3c28b0aae459a8ebc4d90b961afa8e9cf170d8546761258abea31b160433a518b8b0619d28afc25d21453dd67ba81588b7717a42dd513f895e118a89cc4bf096a118a4abc179217108762e69154820b041410e817906260b6c0858956a0eb196421c8f9389da3e4a10ed1d3043a041426e90749cbf13bc72f51218172464c5fa508f80da01c411e4a218252423a10ec105043a041489086a109ba17345105121a3a60cdc1998f3781fa3c965cc8bf51e6e274a510c31314423c9413ec2fd04fa0882510c31304460a1c0a947b9944246720c0c31303021ee2855c64d023244fa79bc65514ff42ac76941059e6e03f4082831f066e274c1998b9917ea29fc855c0bb17bd3cde79b82db23a53cde08282f70626474c6d3c17902160a220adc6531da50416082815b2316056c16b90aa94ff4484886415b820a44e43518e33020a44e42f881050402090c07e8b9922c6369c89c86c111d623bc134815b14fe2f24526861d010a162c79b8579059635f289ccda701fa23ac477810522be42ae07e88eb11de0414855810501fa2e645fa89d3066213cc100824301660564890c7192241369e07e8da702093dfe18991d69b4f3d1447588ef215535c66d381cd1ae129fe100831302f229fc1104a3d866228f2426c25d056d041607e8b19049a03f48c680fd062623bc475884d233a05e47bf825d03460a2408981049eff03f4426919d02f223ac477831302163dfc14481fb04c244e42bc908ca3b304e40f8484d81fa23ac47791d302f207c44268089020b05e41898104a3a703f48ce4f7f82f2059c1898071109a3dac29281059efe3cc417e8104a38331540eb8c5ea373190414551998b2214ca8c9c6551da521360bc8313008a010c42647ef8fde35ca8c8c5750ce9417e276833106e2047c82f5183865e3eca13dc27b06053dfe0558f7ea2c703f45f9515f835238cc35286a710da14ca51ec201047a3d1405985d9147a44328abc243047a15fc8a0c071205142ae43685eb0bde454c35287ea9eff0c4c0a580a51efe0a2253fc86d0b7a45020d8c1fb03e601c40d84a3d9e324282436c5c922ad1ee6055821e8f631ee43d8484d9e620bf4144484b89ae460a3f7cd710376369a39cc30b0d5d08d633786d881fb095407e82350fde468c79482db131a21a44368327215618d431d915310961d2c39c825d066642fc0ce80b314fe0ae239cc98d064e46e455787e90592195439c833923263b4a425c98d1e363c5c88691b9016642fa3f7c4dd0216458c83a86a10216458c719831704ae087431a863b23221fa43f687ef0e721c64379915f04ae0c9c8e0884d109628f44ba833922a61954886919385c20a7c05981910481464618b915f2325458e18b8a2105b6457e0bc895792ae0a228a1c1a10b22458c12050ab82160c5c26e81531e8242e485d86bf05ee0bf402685cb0bf63f2c121507584020c5c2e686bf0506088210ec10b062e0872792d15f060529fe3268ed292b7193436149578b9a44e207ec0fd232203f44ab82db04ae29fa4abc10b062a03f44ad895704ae093c53f8b4902f241d48a145bb8b760f8a363c64d0bb21b1a10ec4dd2172054c10e86be92bb173c111423581fa476418a810b12ba097416b8f410512156c0b291d3066638cc1818207046a13746ed8153009a062c0ce821905720464094812d024a193401489451e5e209c4a784950872137c1928f92846b097418a91d906660c0c719810b05ae0a247a0855b1892256c8d482b9033a08d48cc495d81fa474c08583151e4a257426e90bb0d7a424c0a986350b9a25842f89133215613d433c85830aea3ca412082db22c73fa40fc495d989225748c84f2584ae095479286db22c617345774f25a3b231244ab895b14fe2bb419b82db02f23c948a151d381fa468c8e985cd21261b6c8b151dd8e2645d28edc17d0511476635186a11891474e1278b48a3673c6c8c2495d840217c44ae9013236641c28c8c25515d91af62e586bc81fb464407e82c306160c9c19c874b1e2e0b5c16d8257232728f482289749d8713bc761519181fa0b6c79480fd05b646448a8918b8be2462c8385191a32203f278ecf1b118b0c948c240fd918a464c78e86c101fa09741998f411e52067410c82b9239f) (ReplayFast.packedGroup 6 0x42b626b90aca3030b648c0512f80be44ba878c03121e137be0e08deea3a70b648e95171841245c2761c32f1d853c068fe8f008efb13ac3be474786561d1a7d8c1191f6140fe19d903e88fb196423e50d186664342083c365020e00a2802c4e5200a13fa96acd87074e367a969c3110d5d4b4627284e712f14b3e4dc837113ad4b3656190d5154d11160808444a597139427384e113f1498e05c9262a277139c198913aa2d702e48b54d5b81aa034406c8d5a9ab3038406f8d58a50f4a1c28052c98b0a14ca963c0df01b203846ac527582b20364280518f88ca118c31f8db3809e0dba6b2c3311c7935766ae8d6501b636ca743c40f231d37f626484c714c5082e10585a49aef49d46fe80e11ac935d66ba83951aed39fe73f83971d0d37f693a8dfca58b4aac95652c39a922ea2956cd87255a367a6aec0d101aa3572960c3170d7d40168028792a57f139483d4a93849e095454940218042004c05852af82ca4aba95ec4dd0d7d4aee1938e3ca573132c2648a68a56f0bf412e861c90970c5442541078882041a7cdc2611f354ad61d78eb0a56717348e751c1a38207540ec8cee907320f41278838a563128452f52aba5563adc1cb8ec8a55f05a411052ad872a363a955c3a3075e3aaa954c4c9098e2f42932c4c9098e2c9a4b4d26504ae25a28f3c5570bad37ae8f38fca888b11146f552a7825a21326bdcd7b03aa075c6cf4d7b9af607647494c7798ee036c62e52a59a9225b2951c54d0aa20a2a950c4c721a94a7e26584c717d1389632c8e24923b126424e89ee84fb0c4c13e483b8992131c48e4835906a095441d4c3b8932127461d529d862e435c35f452989ca44ea28ec51d0a514a6e26d8410a5331b7433d84dd09854a460b29290a52f139c37a8154a52b09541278856820f097c08340958aae02526f5c25f1bd5431627390c502a94a4e31f828a9f3718dc7cd52558efe1152929d25524a52416250849d12094a460b381f09c970c4c725518f8aaa463a947c2c306710b2e16582d1059225b2946c3350cce489a945c0732513011c04952879ed2055a942c4e7218a055a13fc047239909e613f8278a05f1a8c12e902ea4e749ac9395283893212745f252818aae0a3a4b4c25512d149fe26584c913c549f68228afe940f092c58b4a019402281a93dc4cb09922f5a93cc7730a0149de24e8a1ea4eb035406c8d96a4e7260450cc24b132d281e50c824d0496281a50cca8904a62862738c22f045639c2938c5230a3219028dcc16502d646e2937c07500da051a4b5d26f049e095c4b5526f932e09344b751b98a6214848dc526da26e0c2c799526b84aa093c4bd526989ce0c94933c5011ed20562932c96f04a62602931c32d21dd0b2e4b782cb13714986164897e978b128424e8bc4948712845214c1b899613242638c1aa4bf10c45e9525d893a2772863c4e7064a431a8dec28d0c2e477c8de4a0184aa093c12b8a00a4b7138423d52599bf235ec0678dc6a4af2a241888b1aa4ab293c1888a06a4a729247188a4ea4a314bc28f8646a49f0c9c19289fca49b13547cb86baa497006c1334fb5821a054a61ecde91f6a379a5c5c55b0c852e165c28c3d17152e163168b84a29f135c8a7471d810e1c747d252498022003c06242678c3e099a923c25b05430ca4150523789de02f491b524582de29328e9c12523a546be18c91aea293135c18c80ab2291465619791948f4b0ccc3d24b858c562e1207cc32501f130ae83b8c2aa4870c1c1848aa0a4830c2c358523f888a03bc17f84c28faf16043eb523d88720d3422a523b86520cc45de52398b9e45ca91bc5df24291ace18786b284ef1c4c39a8276a1570ccc0ce833109e6086485582b8a1c344248c2429f84b60c8482e90e1053d4336011801d219948d62ac8646a46705ec0f951998b2a4662918c659092a1a5a917c2a908c930f63178c3ca45b186c321522b8cde3fea310c621088a099a6bcc6551af148a69148b6505922d5a914c2cd058e2e62913c265057148960ce83331479488e12d8274a44306741998f44a2f70c9c8bd521ba436037c0708d60a43f380490ec0d51b39486e6e880db1b393dce78d8f171ee548661839210a42f05940b381f2a42b0f6c2158422a42715940cc5211864e483e1668338a41b1d2c78b8fb2a16f07cc85b81f8a417185c33a4235866a08d2904c5770a65481e0ce8f3ea40b179c17e8218a3c72bb412a8bf2a3a7098c10c50b7808e42da8b4c04d22cb15440c6515da2523cea3d2cf1b1e2e1e9417e8f72a2871c443ba505d86420ce27b9c3311ee541161949168a02f1f543ba4e9f9d3e411238ac05520b90a8608f84ed05421c540ab4f5d8a9a190a79bc225044237de0268f629b8b0d241a184608097013402582889af3474c3a547cf9b8a35e40678df68e9317cc8b241058caa386207ec105202e0b6c07e88ef0e921aa48f18f5d0f9e3cda082d01705b603f447588ef0e92457418b91e3020a424c85d86350c761af48a9914321b1405e0829016a2cf0c5c8b386bea3ff052c84540198032003c05851f389e60cc40ab51cf862e18f426a86bea21b0cc488651a9a3ea011c144516387060f5280bcf2923851d263a4810501fa0b6c8e14f678bb202cc1204f3d887a229e1ae8f668e931d248f1810501fa2afc4778253149a1f3e199825d033a0ae410c83151e82)))) (q (q (q (ReplayFast.packedGroup 6 0xe743058cfc9fe3471c43f819502ca317c2a885912612315c1a5920918b2314c35386a50a664ca463392fd0ae201ac0d986a50d4619cc7f88674a653314c17d82ff0c9a0a6415c93290b2e22e2994cc590722316c993c60b18d1482635386a5068a482280dc6a7098212ec25a8d0d19f60d143eb47598eb2406a43fc87f19ce4c248e3859119dd21fe0ca81f9032a31549938ce9072e05942a8859119a21a9c18086a505f614cc994823f19e608b443f53298bfe33e243fc59710fd4c9e35386a502ca0d148e38cef0aa248228e3c195238d4c963d68feb263d4c8e1fb8358a643344c6818d330afa4c2298fc3af0ec51be637c931d9a5e3d548a6531b9a5e0e8c62e48c3832a07e42c888c2a6330c0417d823f0d46335468c8299045a2c1c3298b0ca61b347c980cd0f072e31a2461c16505fe0bec15b819503f2154415f86a70d4a4c2429981f9097612fc1a2849105fe0bec15b859726024c344618c671a3a0e5c68648c38d46230c14c829d19714c366298cd5072e334a461c8cd0ca6230a980c4bb097e0d1424882ff05f60adc35188b9121a24543308cf719c60a5c66552fda5fa317468983971a054bf697e8c57074233ea97ec393075a316215fc6a50d4646420cac1df03d206541c78139057e1f8c17f82fb056e12ec35184bf1ef3122433b4cc599da0e7c67442bf857e06540f48f79198940963468d1a998b33149818d129ef304e40ca838f097612fc7bc4fe399f21a1c6ab4cc5873e4c022d1c5a3072a0e7c68145a39a260eac67d42bf827207b40ef8cdb03d233bc66181b3057e34542b8813f1a5e3f8c65542bf83da077c66d8195071e07a40d98139057e08b41158d3d0b46324a15fccdb19de330c1c78cc50b4634f42b5813f1a5e32ac7ef846d08e60afc6a04cc599b633bc661829705fe0bec15b838f060208f45808d3d027e32ac662856b1fbe11b415f4cc59a5e12ec25f8b090916125c5834b018d4e1a8c98c419583da077c0f4819503662c040658cef19b6331409c8cc2998b1a9c35180671efa0a5c25b855f03264c4469e41959602032c0f481df03661a9c17d86a305fe4bf43d48f5502720adc98685651f8e4c6c35284bb0d4612fc65c8c85198201b40ca8ccb198a32f4244806b0cfa12dc2bd8cc6998b1a9c26084bb096a05941a285810fae4c242ab855b197633146648357197e0f041494195998212ec25f864d05323f042458195197a08b48128cc6a637019c7be8ff3032e12dc6798cf704524c52986c1df02722c047d38cb7261a4c2c66a872519b14c3609c81df196e07a466882ff05f60adc25d84bf261a16046718cd9091611cc14d809117414c361a286a70d4a0594299855b26194c662be85f6a62f1a1c3428cec96031e9c3ab81e903be07b40d992fd19de336c5808d15262e3f04697531783da077c0d981e90f4e4bf466d8757160234542b8806b1a824c5c0cb872d0ed63eec236931b0af64c6298dccdb06020bec11f8d3d0712032464953198d4a1a8c339531783da35040ef8cdb0d4e1a8c114822d1a7a4c562bd85f6a6131a9c35281650686157429943578a7e11341f88356960307b40ef8cdb03d21a9c18084c109760bec25a84bf02ca0d149848d05160235043eb85350aae156c0bd8d2f08c234ec69f844d091e0d5c01c83eb07e231e46918fe9078208f4649822b16412c060f681df03d20d1467786a70d4a0bec17f81650c9a0ae458085330ab61a0c69f5311845217da580ccdb05320c0417d857d047e34f4116809116014c261a28cdb19de1a9c18084c10d4a12ec17d84b505fe05942ae83bd0fae14cc6a082b90afa0a6411f8d3d045a2c0297ec6a7098212ec25a816525fa0d14892855d0fae4c12892d30919a244946735309868a1a9c26086a5097612d40b293090fae14cc2be931126271a1c6865311a03a1a1c6a7530f9a8a407468353098aae156c9848565261b1a3467053098f7e4c1e3468d46a5fb4bf4983930b26123e7c673530b8ac6159466a53098f7e3e7c68385fb1a1d4c1e35386a502ca0d0c2ae85330af64c1698093038d221a1467b530199da4bfe3438d36a5fb4bf467486911a254bf697e8cf30d2234ca97ec563203a163429b92fd19a6341c6f28d0f0c1233f297ed2fd1bca4c0434892fea60333c48798ceaa5ff34c48798d20a5fb33443488cd8a5f733647e38c90a5f314ec29c8d0aa5ef07040358e0c80c7018c0e0822b1c19370610a8dc0a5eb01c402381df012538362b28e0ca5d70c9c26592eaa5e7139c2659266a5df02ec2179268a25b0b2482e450d806615041ad445d81ce00ec07b870308ba032c391850d02ed1c7610a81cb0e3937de1418df69fdb00cc0ed85631fd936560db912c9b17362c9798d949d5f4bbc7638eaf074a3b42979ceaf075a3b426c5cd8b1b460e5c75f4d8b87260e846c552efa5de3afc1c88ee0a5df0dd41cc92eea5e30a540658fc4a09706cc0434fbb8ae23eea3dbc3f700721edc82552ef9d6a0e4c76352ed842a44aa975c30b228a14a43ca879f1e3e1bcc974c7390d060ce2973c25d05ae3f3a3e5c7cb0e714b9624e862b09a21a7421c84e121361e4c3ca877f1e3e115435786ab05c60fbc39852e38942140a369c3370da54b8628183ff24214b7e2df83e2a5bb174431c86bea5b70cc47d952d9860e483a96bc4e1093213fa8fec32f0a51) (ReplayFast.packedGroup 6 0x5f63018c6880eb00b40ee81e1032a01d462f8c550d22317203ac02d03c201d47e6802d03c201d40ee8cef02fa4c242c18d410d1234ba0bec02d03c201d402f8d050066412c02f86f71f4e05f46a0856d0e120dfc661807b047234f47e484191926348c6a186091a7615043db8fc318f108e635386a30afe17dc11c8c930836348c0fcc6031a8505f635386a50d46160c0f5867508da067487c85690bee34f203ac02d00ea4c242c1817d0d224bfa0bec02d00ea4c242c181dd262e33da03ac3a30ac600b40ee81b303f201d46738cf5050e05f40bc8f9f00661ea47aa911d07d6036c06a8c6f1f96322203ac0750746017c7f642878d4a1a845c5407583f2342c1d1856300be06cc143807521f10a1e3b6876b0dfe1eb404380db0f7e00bc6388d0719420a1c898407588da00b41d1807519764c4c3cdc6a50d46160c15a867c80eb11b435286a30e1201d468641f9805a07740fc868d19cd07e60d983a300be4c9487f41eb8d4a1a8c03ac5830ce500b60ca81b3005a01d462981eb19a60ebc37c930b1f3e1ea47aa8075032a314c0f58cd303f2064c3cd8ce08df333641a286a7098212ec25a81650d0a338c3eb855b0df11e6e8a68cd883d7065403a8c5303d6038466b46f98d1633820f5c07503f20654629805503d61a9425a86a1097e036c06a8c6d190e10247e5814b1e12467c5c584648b0f1a94351918c81d70ec462e4075832a01d401680eb0a7331940ccc68b18b903ae0c981f880eb07e40c9802d00ea032c3d380eb074606cc0cc856525f216320ccc1f9005a01d439680cb0f4e03ac1d181930ed63eec23680db221614e43458c7f03321be229cc4c1097612d425f85391a6244c489e4539a6120dd401681f903d606cc35182d5033219dc29c867f0b0e418c01385fd1a551be68988d4681d701d406587a70e5a3fac016856503f206cc35286a101d62c0437c855d06861a9c26084bb096a05943cd85391a3634d43eb86851aa503ae0758b018326017498f887f9a161a2c68140eb8d4a1a8437c80eb2236346c3458d1281d703ac1c783b92216345a075c55d06020bd425a84bf08a21e74232822501d51e6e3cd83b50b191e6e35384c1097612d46888d290fae04de33f8d2a80eb017401681b300ea0edc1d783a3026d1d8e68d867f1a3904de25b932080eb07e435286a10df206cc02e802d026e1d8c3d68feb263e01740d9802d026e036c3d384b71f8e37a41148d09191631c404b879b1fe632ec03a8b011bc633ea3cdcd090d4e1a8c98a8d0c8ec74be40d9912283271a9435086f8826f01740d984b7032604dc0708d268a7b1bdc7d38fbb08da19da09bc193005a4c240fc86a50d4215ec06d887f026e442c33f81990a7a44c45c58c7e8a7b1a943508b8b1a8d06662ae86a70d420a0c0bc8d4718fe103c2eb4137805a06cc0fc856500ba06640c993090af61d8c6f482290f3621fc7f982950f4e3e9c7dd813708da00b463b853d25f531de0708cbe90ff0384695479b8aca1a9435086f71fd63e9c3d68fbb0b1a196429c86f91aa51d8e984857b0afa1a943508d1d0cfe346c37cc2831715064e0d9805d096e00b47e393091bd208a42b281930f4e036c37c857d0af61d8c6468d1d18e63fcc04b906d19791d8e98481b3005a15947e3805d096e064c3d387ad1fd6036c37c857b1f4e07e40ca81371f8e34dc63b8c911fe6025c8378cc0826f15943928de71f7a332c09b8cb28df33e9c2ae8c9518fa41fc04b8d331a32378c3928075198d064e0d9805d096e4c242ae802d03f207ac0ca86a70d4a1a8488581930af635142038d330bae1a2c8cf8b8b1a99064e885805d096e4c2437c857d03251be69848587223635120c9d3090b0e180c2fe910b1a9500b60fc81eb032a06cc0b28c5f19b640043b186f906860154984855f0afa15ec68a8d410f1e330c43f872d0f36324c016819290ff1dac43f4f35812e3cd20c9c05d0d4e1a8c0c98d410ade065c11485f70afa3454803887f9f7a34ba0c9c6a70d4a1a8c2bd8f430bee0a540c946f983f207ac6829001032a317c0d982db0066336c02e86a50d422e2c69f86f9010d064e11481928ec721fc80081f903d6065462f8cdb00ba06cc69e84b70e5a3fac1c487631a090e2666d805d1a7a12dc39680db18f21dac2b5855d20fe34bc68a87250712330a43fc1f903d6065443f8c5e81d70a047d0402d80ea00b40178c7901d632aa71dccdb0d4e0c0417d86a3047a324c2fb8e3b0afa3452800c1f903d6065462f90011a0a4bf61d68d2ea00307e40f5819518be40047f88d14a00307ac0ca8c5f1f9b0e84697438999b60c0417d823f1a7a0e24649807501b63f3463c4ff18aba036c63c907f10ff038469141f9832a21fc0fc4b518d4a1a8c339867508da0a547ca487f8b2221fa466c6531aad230e5a88b8f058e2d6a43fc1650aa248247f8887f1186065435386a5261214cc4668cfb006640048e3c3a91a2240863058d1ea00306cc35286a32002335468e90210e5a3fac0e148cd919a00cc1cb91c725fa0bfc17d82b90d46165c48a865511714bf667185710f8a355c11685ff1a9d471e35286a3200319cc09686749f2b3e547dd48cd83661a943518cd30ae2233468686730cea11b414a92fd1f8a400487c48cd99a615c40d982fb05fe1934810829905721cb43b586a3119a017c3298d0f0702)) (q (ReplayFast.packedGroup 6 0x12fc34586850bba31946a981c70f923382514c1d918c11cfe2ee82ab032a12d425f84610e7e341469f88390d1e33ba41cc44d0a8a0dd407584bb0d4212fc0a18cab01ca1d74383813d0912330c238904f0c5a30e239fc2ab01d6158c97c873f1a1628a43928cc9027a1cfc41c4a2981d61d947aa80e51962050c41cc1d719e91cfe34582ab8556179439f868d19d91cfe0ca8d2e806b3e9c06586a70d4a1a8c4218a5f0a66160c2bd8cd31a123e642ef80348bcb34d42eec55b0e7d15c668285450e12336c035857102be0cf425a86a10d4612fc07884530dfa11a43ab80cb1f4e17947dd8f990af611b469e8677052a066c2ef85dd23c23102384c6a50d46160c15686748bcb1a9435186730cea11b41568fbb19b50aae155819506ea34bc69b8563032634d46818d2f01d620e42f28709195228a462e45e58d4a12ec35184bf0bca1f2466c4a2981d6001c25a86a1097e420414084611a6a0764443ca5d14ae18c451447099a0603ac38448399a0634bc07583d30e131b947168d3519b2050c65485e588a607047ea42ab832a0dd438482ab1a5e17941e942ab8e1219340ca837501d6001c25d84bf1a5e121c2f28c5d0556330423c81d914b10aae68181951a5e1c242f28c5d01d6001c0ec84bb06ea193425f84870ada1a8c7cf8a5f14b21e9c33080cb1f8a28d41558cd88e13065498b8d2e8bcb1b9433f8d348a1b01442f24195832a15440758007096a12fc41c873f08c214346818d350e1232a4843868319d91c262b6805f0d46114c37e87571f4e1c241c08cc1110e194c53c450d90721a040ca88390c9a154439f86891f7a1d947aa80eb1a1633d42869087089e32c2286c50d0c0e32ba443c1bf03aa33647c18cec90730654075883906ea1a9425d86a3097e34342ba87c916a2334a41cc4bf096a154439f8461032a0dd407580070d4e0c0435284bb05f61a8c0b28cb70aea1f242998601047e20e44438ce116a306fc5a8483999b206fc41c4887889a21241268886996f182c6ab4cb3a3c21d5a657cd471a621a04013473f800e1a94350908122721902395cd4d210232ba143cd0f1a7240546aa41e1837e33920e2c22d14350656993855106ea001c35383010d4a12ec17d84bf008e0f2c300827f012601bc97a82471f7e15d465b40eb871e06540e281e11ec203ac143860b26010a1e143839d072e33f2143cc5b0722315a075c195071e07847b080eb038a31648e38cfa83c307140ca80eb071e078422882870b47001c26084b50826445c20841e183c207140038051022245920f0c1c5000e12d425f81e122d2168c83e8465038a0e3c00385510b3215cc2ba8579032a03ac25d82fb05fe12fc14182b9090e1cac68e931919d11cae3958c5b07323172395c39d074234822d1c1c5000e078488b819501d6130425a8411050f182c98641e1800e130425a81e120b2104c303841683c30c0417a9134838b07140ca80eb18be34541d0931a838b065407581c507460a1a0e2cc59073e31720cac0eb000e011c0ca91650e2a07142d18d14838b001c0ca8715008e459407581c50b4634120e2c39503c1065617d819500da01bc038801f01d61a9c18086a505fe05943958c8d19aa32f40e28d150aa214cc11e857504560b0468e829d160a02ec4ca41c5832a01bc0758cbd00e233540368c8d000e0bec17f8cb90586071414b82b712da02ec51c472b832a09a417d806d00de01c4003830105fe32cc1cf8cb905860adc66c81c5198211ac14b872b0e7e08f4169824f142d32e6075838f096a12fc2d18cc508a21b948874cb3832a0bec03684bb00de01c40758007060212fc11e8cb3197615d42b98cb78922051417d82ff058232fc65b8cc719723214115841f037a287265fcccb190e322465f8c989997332c6688ce319be11e414d822f160d332e6dc8cf31a9e32fe0de84791f6132ee17d8301047a324c66d822b028a330c66d82fb05fe44146774cb3832a007c35386a502ca4c2429985511a0a07861c98d2e832b0e3c003928881d70e3c0ca81e101d506560ca80751966341403a8ff0996706541db8d03196619fc98b81931a6932ce25d834502ca12d435384c10aba328e3eb8d3699231a1c33f8ce70326342a3b0c67f1a9903ae0ca8c57071e01d462f80eb0ec2316a5c5c67f18c91d8600390590aba0c0417a911b0dff1e741124195832a0ebc1c783ab03c23172016cc6318a60c0417d823f038200b20f0c00725150656003807525fa317c1c7928a80eb05942a89208805b08b450b4007805a001c1c78f6f000e01d401681e1032a316468a8287876e344a11cc6031a3d001e6488075005a078468a81dd19d20654659800722b21a94350868d1716346a003cc9100ea08e401680db18e6013406a8c8d050e078468a853b006606cc0c78fcb04d2052c1f58ca306b21d743b087070dfe03dc003931e9967324403a802d03c234540ee8ce90ab64092648c239005a07740f0816500fe1efc2ad8c9101b6035463c8fc31925324606d80d518ee1a346378fc3191131de63f8fc3192d0a1e63b8075005a07740f0816519f6339c68287bf0ab60a1a63bc075005a07740f081650aba4c243df858319d234543438d1c96033edc30747bf8d4e1a941a292c8850f1a34685423980ea00b40ee81e1032a1a9c352816518be315462c83450b0a14cc2ad868d18c9) (ReplayFast.packedGroup 6 0x1a9c18086a505ea05942a880c70656106c64a91f10449009e09a85a3007a0dd40138419006a03ac00386a70d4a12d435084bf02ca019488b85570bae03740c6908d120624641e883f303ae31bc28686e508d2065463f8453125d063601e8007222e037401a818d07e6075c0ec81c118de312c63686e50b0631fc33f8c80831b106409a85a306ea03ac1e68bf881bb037c63c4065826a168c01e860f004f10642b480eb000e1a9c35286a302ca154406e85331f7e24fc48c83f107e601941ac81ad045206341bd846d0ca607ac013418d87e2001c00b818d01d61a9435087650ece3d543de85e30a120df46a390810c8240cc0ca437d8d4224ec07586fd0c560654088892e86b30c0417d8cdd047e08b444240dd883215e42a880eb0d4e0c0435282fb02ca163c19583f107e6019466e823f045a2c7a032c0070e4900f606e8d05007a341c3028d0e807b04d467e803d1a12106401e8d090ad204d403280dd1a0a154467e85a301d61a9c352816506560d641fa87c118e21dac04b837f00ae031201ec065000e1f946698035037e06f401e435981ba34142a881350b4603ac00386a70d4a059419583590abe15cc2bc8d0919a6166c80f43598d4e1a9435085331f7e24ec2d48d0f0bfe34242b485e3045208b48758cd286572fe448c83f680cb0374682813519fa03ac645841b00ca0cac3b3406580ca1a94351837f06fa157c2b6846d0ce63432195c7bd0f8e34242ff8d0e81bb00d400381d703b207046738c5719a601c46df8570807b339c0a28c56806b00f401a8ca101ba052c63840dd81420374003803d006a3284028813501d60cac1068217213e341a195c30105ea343c1ac832b141217ec112435986ea0f3201ac135007a33f400380351a0e445c06f8c7086570cac67e403581e204d401e85a301d6001c35386a50d421a8c0b285a701ba34142b185370b1a1e9c1ac884314ba294c2d98a090c1e18a401a8fb71a1a1514669462981d6001c25a86a1097e156c0c18469110e342a2b8cc911a1915167d380cb067a057c7e28fbb0cba19843708a830b5229aa1acc375026a0f3406ec03d026a03ac00381650aa2037467e86a70d4a210c29985730657342420c8a5481bb33f435386a50b1e343c29985ff1a121064423403d826a168c07580070d4e1a940b2832b007a15442a2803d0aa20374078813501d6001c0b2835922721a94350864086b303c435386a5096a12fc2348d2910fe114c42483f6807b0cac06e803d01e204d42d180eb000e12d425f83590ab611a42b885630c5246d469446299f463d2487f45719a4634fc1f8845314c50d66195854101ba00f409a80eb0d4a1a841ac85630b1a3f543d4844908a63d547d1857086b30cac2a085a701ba00f409a85a306ea03ac00386a706021a9417a8d2307e2294c422835907a21d5c3ad80470f6a062c10685b71a7a3edc1128e3b201a336a195c0dd026a03ac35286a1065634942ab82ab1a46158c7ea844908a615c63208d288657177406e80f1227204d41ba80eb000e0cac2c483cd14ae113c2298d34865703740789139026a168c1ba80eb000e0cac314845314ae21241e68571000e1a9c3528165222e155c1fb8c788657001c1f98a6308a6351c19585f91a7d0a063518d3b17f6009a06ec007096a12fc06e908108c20a02314c0071a8e445c63f454587e2294c42283f78b1e14ca140c00701ba420409a85a306ea03ac35082811a5220e42a28c7507ee0f4441f43f7800e420469486a1055634941fb8a690c56298a2a2c007210204d469485450b4603ac35383010d4a0bec3508165222e3494314855110fe28bc42885330af215cc66b823f1a4e08b45114a2f8d4e1a942c785330c56212243fc6a1107f295c3158a5c8c530dd419e86a11a460f442b18a57107e2974529858d0c5216a47894839850203740a18135000e42046948ceb0d1e34823bec03926450aae3028d2c8503001c06e908105560fc41f982810ae21c9688b8605190515c62a880eb000e1a9c35281651a8e15c429985790ae633746f28d448ae321242268d3085030fcc1f8800721020a042b88c6f18fe1a3463c4571800e420488b8cf1260e34ea140c007210204d41ba80eb0d42143414085571a8e0f3444342ab81ba04d42d180070556298a195cd4d08322982155c007026a168c3508a69099e1a8c535884501d6294c1ba86a70d4a12ec17d82ff097e05941e68551210e14cc2bc85750572121c51b862b14ca0cac3be40dd826a168c0038ca5032a44e406e8a63000e1a8453481931f5d065600383f107e632b488b8c6a81bb04d42d18ca5032a1a943508641026a329400382f505fe0a340c68047009a313c06e8c6a832b001c17a84b50d420bfc25f85570ab6477c6568cb108d20fc45318a690c6228aa09ac5dd026a21fc15584bf096a118409a8571032a0dd40758007225e20e45178a5707a6050c345856319621d543ab8fa70e4a04f46644a2f889a113c6328143196120e609a82ab0e7f1a2c3488cf4826b15c4155819506ea03ac00384bb096a12fc68285dd08c234fc2268a5707a620e439f81350912330c2388a728e7f33bc69f82f505fe32ac1468271145d15c60ca8a351a0a0aac1ba873f07a603ac25a86a1097e17742308d3f18121a3c226868116d633bc6a082810ae232aa51ac73f05560dd435284bb0d46))) (q (q (ReplayFast.packedGroup 6 0x20e20d8419192901fe5ff8c03173e417c4ec405798b2318c629859b083208b48118f98808f12ec17d86a305fe12fc09c82b71ef100f62be860e806b0c0417a8224804f143423240018002038401a4001806a109c2d1802701d61a9c18086a505ea0594000855100ea33ec62c80c7007a345c11283f1008e346419591f10129011e2ff8d1e807b009c03a86051a3d0006013800118b200d40138cfb1a2a015c68b83f1008e109c2d180eb000e0bfc25f8165007a31cc0418cd5038237bc4228c8d00da01fa041c027006a345402b84270106183a04ac41d1919020e0138007006a1f9406c8c8c807b14ec3db80d1007a34643f28c8c80af009c67d803501d6001c88b8c731ea63d543d480d1191a00f43f28d19203a075c06f8ce8807b335498580828003000401e8056810707043e9403d868a00d421385a30d4a05942ee80830d161a146a38d53007a16048464083868a1a9c26084bb096a05946988d350aae19fc6514057800200d40038d3b222e0372000c345006a03ac35386a502ca015c04180011a0a34f42be85330ab634fc69783570eba1c1c09c813f028a330c6558cef04e2413a000c0011a0605143488ce68003059400087bf0ab600d400380951a9a1f9406c8c96812b059400087bf0ab612fc25a8461006a0fc421385a300e60254229844d027e32a204ac0070b0a298c7b280950d16075c6764095800e12ec25f870f220d000601a85a7068a109c07586a70d4a0594307857d0a66156c0008ce10d163362000c1c10aca15f429b86a70d4616343d48f551f4600049888e0c8107015c1a286a70d4a059462f8c630afa14cc2ad853880ff025c01480ff027203ba02bc5a70bb200d401cc4270c1d00d6013803500ae00e403f8d15012a317a03fc07518b20f2c300805d830a346201cc057006a009c01c8d15004e408201cc07500ae04d469e8d05006600d401c854101d6001c18082fb0f6e31e402e808320ce01fc7e18242810733bc69e8cdb0ad608b43e2405d80ae020c03a81351a7a34140c9815f1a7e336c02e84b7263a1c9a041c075010647040df815f19b504d602b807503f200d202bc035026e015c68486031a1d015e09b803500ae009c09a809502fa318a02bc137006a015c01381358472346202bc137006a00e429b8057032604d46a6868b1a6504d635386a30afa17dc114815f03b203ac37c805d1c19015e1a28137006a1a9c352816500ae157c299855b0e7e33b434685e480af162404191c1007214dc07590310b12020c8e08345007214dc07586a70d4a05942c687ad1fd6015c699857d0a66156c301828680af03ac01c85370efa00cc8a68755031a070c06a931f026a015c63b4135800e05942ad9081026906360038ce719da33d43aa9081193d061602385d901d6001c18082fb25ea473466a8c8d048e08c458f80bb13310256003809482bf001c25d84bf0b0a3b9403f870f055a122c7b241378b1200d401c85d90d421a8c2d386dd0c1904d63df8c9c81bf38b437287628073009c01c8d170c12347a01cc00700ea00e469d911718f2036c04a8c5e80730d1435386a502ca00e42be85330aae180c6a5403982ca00e406f87bf0aae3dbc1e08a2881bf001c0e081d918a602561e0928a807304d406f80070072351488b809518fa036c631403981d6001c80e87a91eaa04dc0af8033007231848888c7a82bf04dc075800702be062c2ad8d47091e34c20afc047009a318406d8c7a826f03ac003909f007a00ac88f4135804e059468385571922406a06fc34501d61a9c26084bb096a059406f930f203a155c3df87d7224a353c0c9876081bf1ea47aa80eb000e037c6a2911718fa00e46998755091e1caa06fc3450d4e130435284bb096a059406f85810fae42342ad8d470d1634c206fc7a70196037c1a2800706021a9417a84bb05f612fc0b290670b0a3b9403f87bf211a06147b282251e0204bc24540df800e0c0417a82fb047e037c304822519ba44441168de918c1037e075800719ca08b46f48a1b078231a201ac0271a2201d46918035004e344403a8d23068a1a9c26084bb096a05942ad87d7032634ac3438cea807b1a9c35091e6806b34a43458d20804f009c09a8035007a348c06f8d2903b2075c0e08c5b19d6335c716813681bf07640eb8c5b0dca33aa01ec135004e0aac2a88027007a00d409a80eb0d4e0c0435282fb096a12fc0b28d2501be349c2b4859b031a14cc2ba85791a56335c0af8c75047e08b40df81bd18b633ac8f886e5210e323c6948ca508d2107c889415f82be150419e877d0eae3e9c37086511f75063600380171bc2009c09a8d2501be349c2cd8569007a150401a833d01d60c0417a84b50d4212fc112818d19d6421c6fb8ca508d234a422986fd12921fc4659418d800e007c18082fb03aa06f462d8cd723e2090c87540df804e04d42ff8d2c804f00d4003802701be17fc06c8c9b0fca07846728c69037a051467c40df804e00d409a8375000e037c06c8c930fca336c0df8c5f079a09fa06fc02701be00d40c680d900ca07640eb8c4d191238b43728c990cfe325a0c6c035026a0dd400387e5031a01340d681d9032a314a0d6c1c1006906560369114831b07046364065992607046434027800e009c0328d45222e037c63e4065804e01940708c6280cb00f41f885a7004e04d42d1860f01d6) (ReplayFast.packedGroup 6 0x4bb438d80cb096e180477d415d8076015c0c6800703ce39ca01dc60b000f03ec01b818d0366015c1a1819900763adc7018eed0a8206143018eef0ad2166c20f822f0f8e03740ae87bb1cde0d3c7c081e303be3a4c0038e56830b3bcc01dc19901f600dc1a183951bf63ae40c28343006e0e540c680570ac606646fd80fb1d7214dc0d68e3f038200ec73381e31cfa1c7c0e881c2807706340d98057068639043938f811f4a00ec0e1c13f1c21070601b83950686015c0c681991bf603ec75c81ad042a38fa0d6c5630366077c7338e410e5206163de87c7030a3aea0ccc01f004a03120c2c6031d7d0576776859b036603742f18e6f0f76077c3d981850b6d03762b480dc81f7181c3048ef3068600dc1ca8ebe806f0d141a18eab00ae06340cc8e6903ce3b241d38ec503be39142a4803f03c63a140d98017004a03ec01b815d000e373c10681ac81f70d1402b83431d5606340cc8e6903c63a140ef8e4503ce3b2439087070e3e1ed41d38ec50a9200fc76886030c1204e409f8ecd1d96388470982150b6e09b4073834d01f506661a280570332051474241998332063402b82c3068a39140c883431d5606cc0f981c104aa3b4489585ff02721c6c7668e21019615ac7be41c1827204fc7108e13052e3f84136873d05a506b6058840b1d9506661a283431d56063402b81ed1d920e9c762856503d23a140d985250a5e04e409f8e211c260e347ef872908da1ef43438ed11d9e180c30486731d9a3b2c360822d201d06563028eae83270d141a187d9035d063600b801f1c9a015a0c2ce57042a3bb20bec2131ba5058e0b18eb1072a3b5a0b1c39b07223ada09bcedb07223aea02bc343068a04dc0af80570c16362a0afd2ab07420edc1d68eac826f015c0b1860b026e057a0b1c343068a362a0b0c4f5098504de1a28343026e03be1c9839f1b11015e02b80ee82bf0d141a192ac826f360c09ac3ab1b2103be1a2834301de361c6c783911b2d03be1a2834301de0e741d48eaa81df0d141a18eb1072e3b12075c4e706524a1a06fc5f1105a3e3c44640dd80d608b482884b680af015c1a2834301ba360c1cc8d8481bb0e941c98d8c80af0eb402b409785ae4a9a03fc16102c61b9a03ac0bb2219019607e88aa80c710bc218891880bf10bc40c4057868a0d0c1d983a11d51011e2a1871c80730a9c1514035887a44fc783402d8c7a4b9a013c03f06b5001e10a81c91f490006013802d1a42000498480070e2a00e467582831a521a2c340803480731a2434880359a5615d4691402d800e00042ae905906020bd402b8001005a00d400387150506420498480eb078e0f141dc804700020f141e38035000e1c540168283261203ac01c86890d22180c6a08c5f2382160c1c4405d88e2333202bd1190dfd011e3518c9f19de315467493030b0633446f381c700ad00f667c80398d22350a01ac0070002416401a8007005a420465480010e2a0a0c67693090abe03ac7b083c7078a0ee462e8d2f1a2600bc0ed805f010e3fac3d6858d0a6e34c43048d38805b001c0009059005a157428684b5097e119478480358812101c01a402d8002001c82c830105ea00b47848409220500b600380010e2a0bd417f8fce804f009c00093090072160c2c08047005900e601393050079009e01c802d0002157400384b5097e1b94013403980023c2401c800720b201742e78d3080bb00042ae8f09007a00e400390590d4a1a84320868b0b9e351a01ec02d00720004003855d20b212d425f803d079234ec02e86e50a1a11942e78f0880bb00b4000803d079234bc03f8d15261203ac02e8cee807b00b403f803900024c24003871520b203ac7b08451007a018c2e78d1680c7044417a84bb05fe12fc14680630aea121c2e7828119e21a24698406399de34bc02ec05d19b6160c3448d4080bb06f47e08de51a8215ec69e403d800211447b0802d000e157425f86e50a1a414a016c0e1000e000438a802d050600f462c8c6500ea066462f402d807a0004984855d0686001c35384c109760bec25a82ff02ca038462c8c5500ea1efc3eb857d18be314c15c8c67053200b201ec0e106ea109c000803d261215e401c800720b231842e783d51ec100f60758001261200f4070830105f6314c62f8573047e318c20c822d0b1e2c7a01ec0eb007a03846298c630382379202bc6f725e214f201ec0e100024c242bd80070e2a319c3438c5505062e2a01cc42700024c242d380e100ba00e401e8c59000e000482c85a706020bd411280eb0686157498480e100ba00e462f853700c6025c2af837500ca314c02b81c125ee15ec1148c670f1e41b4628406580ba00042d384270aba0d0c35386a51601018e62f84270d4e1a9462680631602314a01cc05d000e000482c85a706020bd4112930901d601fc01c857f23e201946468d1519aa14dc03140658072001c00090590b4e0c0417a822523e24c242bd857f00ba157c07580dd0836321c64c8c9300ca01ac29b858d0f4e032c7d3900925f503760009309007215ec2bf800720b2169c18082f5044a47c409c82fb060208f417f82c101ba03646438c85053a326206ecb05049a28e201cc5a700ba00e203fc00700020ef4945405d800e000407093090abe015407584bb05f61a8c17f80750ae615d42bc805707921144049827f00de3fec160807f00ba)) (q (ReplayFast.packedGroup 6 0xd0c1a483cf069e41ec3f687190ee60d5c856842f00ea075a1abc21304ae211a1a7c3450c9a04e424642ab80ca084c195827f068a109c21a83590a021e4c78b92bf0c9a0aac2468137025a0d5a155c21300ca0cac95f834f05564bbc49942ab84260194195827f05550d660328343069242b441d435786561954402434f8656194c410432b842620cc032832b1296131c977893e86570d0c1a490ac85a7433c03242ab8ca641ea109c80b06860d2410988fd055642b447142ab8662019424e90cf11b90a9e3268f2a826f3c6c78b8f0d026e41ea14cc4791aad00d601a83451d8e107c775405f806a017a140c30721d109c6264926883db07b440c9195110907b603a8ec30ff507a62728056807700ec6a441e389964b4a0efc7ef0372074c73a41d790662074272909a839b1dd424c8ef481f70d141a1859701220f4204ac331219d020e19785df017a397a02fc05f0106349c20f8c8e80bf00d41a28d19012a344201ac06506860d2485680fb006a017c2ec883b05a503ee02f806281bf10c421988fe806b005c47e801701be03ec00b80350bfe0d141a183d104ae024442a40df800e245201ac01700be24ac01a8429127d00d60e6801700be24ac26480fb0bb214043c987950ef21dbc49f83db084600d430985a701a2436a01ac5d9002e017c49580df127e0f6c0e684c90a021e4c3bc842301f61e5478f85f9006a080490e831904ae08840f68854839b005c13840fb802e077c138801700be077c47e80fb0c0617f40e68601084e17640f187950f3e3c7c379803503ae0c9441941d791fa149400f909305020c2c35783390c4a0b0c724800102f2215484181d7037a39d201ac0352126259a0f1c4270a01077e02f86030bfa073421385d91aca017c30185fd039a109c2ec92bb101503ee02f86030bfa073421380170bb203ec47e82ab1c7903ee2ec801700be109c30185fd039a4aec45a8307059a424c14080fb21d220ca0e6d09303d103ee3a68f1f0e7241dc31281e31295037e00b852b0a4a17da02fc05f07d6005c2958525068a0d1c1a180df09b603ec94d84130bf63ad47638ee70532158c29d81cd035e445c0d9905b006636740ef85f71cda08a497b40fb81f6017c30185fd2126005c2ec82a7065621d412a88fc8657132c169ce3d064e0aae198880a854f21c412a88f6839b14ec01f81cd20b5017e1a38343084e4a6c2e785a7084e00dc00b82a7030a017c3f38f1f09961ac4188842f10c5017e2ec90a100bd0a9e217893e8547138c27e4299868a0d0c75a8ec7072a3b9a143d0c11d810a0647b92bb12cd09fe272827189ce20ca123c00106020bd411041e389ae37120c6c325219d037e1a383430c0217e494d40d389fa03363b88798802f033436d90930b9a0c7435e84dd002e0094058815302160632066c2130d4603340f084f501a6132c416893b12a60c9424c90ce81a7033435181e109ea03ec06f821325de084c12a87f6819b07a4066881504264bbc48c40cd83d21a8c06684d71e5e13d406f84290d463cbc26f80d30425037e0f18212819b084c35180cd1e5e13d406f81e392762064499832505324b5a06fc6a3019a3cbc26f82130852034e280879304fe0a0478d80de819b09c425781e3003e009485780cd0a3e14bc320821302a2091c49d892f110a18ac1918ddf0532382c069850084e309c4143429986161e543cf8f1f0de644dc39c8775225a0ce44978625114622f416191a2850f084c00f8025018a09541278863110a08040e1c337038509c635182711e5e1b34140c6a31e5e13d421484e3042614043c98f1b0f0609fc416895324d23e3c23e80b3111a23241209071033a21c4128885084ff138c21485010f2a3c7c1a18349226e1ce43ba862525de20743ff811708d109c628f852f09ae1904123c4d7095e138c21485010f3e1bcc3cb86ef0f263c6c1098247129220b424e832502b23e3c059888d066e17c47c581c320e2193417e88711e0a0c2445890e905863d02123c4e3085214043ca8f1f226e4bbc40e423987fe0ce2117c4290a01084e012801f018a084c41e824d10f617c441e907104a6217a109c213045d08c62e59092845f001c46942138b2e024487a41f9a3b20ada0f4c4cb099224920f1c4e309ce20620f0c4db1e5d076e3178f2c831b42ec928810d031900de26c80368337066c73f8d7c81f70d1c1a185cf01f5074608691ae838717c412141c19e4643a20ccc327033106b618e81528317062c147419b9aea0e8c1d78e7a83330c1c90692108327096c1638659054101964778827032601920cac56f0335064e1838325059a43a43a58f1b230a24da0c6c343069213542314185885e24ea0b1c32f200905761938528826f0464326848c81f7136c057841681bb1e5478f907680af10c4280403b9f1a13ea01bc347068642d201ac92b0f1a21d2003c0070942001c01a849b129d00d6236800700ae04e409f84a1093e0d141a18945006a253a003c057068a0d0c0c681b3006e001c0b181e70076399c7578eb102c617fc30281371d7210642cd80dc807700dc1c8800700763b641a18163068a065201dc037000e015c0c6834302c6079c1c88e6b03de00ec0f6819303664bb438d80cb08d604e4711403b9cfa0e4474440078076063402b800703da396c01b815d00d600ec0c6800701f606cc1a18ebf1dee) (ReplayFast.packedGroup 6 0xf402c8d1f00ba350c0138d3901f632d40008ccf00d2343c2a4839301ca1d5c7d3806f18d2113c25f84b508c63e0c01f8e2d199a0a64602406f8002333c0dc8fbd19ca1c246ab4069800e016468f805d1a86009c0d9803d0a9e36f46ab856d01f632d40008ccf0d4e1a9425d84bf1a72121c237806f00d224243b485331fba15e467281b900d631a409e8ccd053a40ea037cd39004e016468f8001199e06c40da8ce4804f009c02e8d4300b2347c01e84bb0d4612fc037807d1a720e8463481ef20164ac4243849b188901f60008ccf06020bd43518d0f26020e440f78d2d0c0e08846a58215142901be02e8d4300b200f425d84bf00de0afc03682af091101be02c84bb097e121c6ab806f004e01746a180591a3e00f403e8d39199a355c17d82ff074206c46348ce5058207bc14e8a3a80fb009c02e8d4300b2347c01e8f8319ca19547e287271f0234e41d0817518d101be02e8d4300b2347c236806d1aae11bc69c406d8d4a1a8c2ba8672804f01746a1803d0d4601b4236802719ca07940f588cd14bd009e003805d1a8601b435386a50d4601bc6a88573004e1654299891108da1a9435186731199009e003805d1a8601bc6a8857300da11b402c8d1f0002333c35386a50d421a8c4208a5d14be3f9c2998d550a6a153c68780270e4e3f1414a86610cfa355a037c06f0bb2064418082fb047e0712037c0070bb2064402e8d430d4e0c0435282fb047e08b443e919880db01746a180591a3e00f4037806d1aa215a4034876d0e5e00fc0b98ce4807f12ec25f803e80d33eec1c08ce500d23e0c666406d800e01bc02e8d4300b2347c01e8001199e1a9c35284bb0d4212fc2b9806d108229747f385331aaa14d42a78d0f004e1d947dd8ce5007f3e0c3848490804f00fc7aa8f81004e18c40bb406d83de01b4634406f80ba350c02c8d1f007a29640f281ef19ca31a40358fbb0eda1cbc25b8d5100db03843008d2c80bb34e4037803d0002333c02e81bb03a633947168c6880bb016468f8d39073e00f4351870919ca01b433b8295055e01747ca406d80b2347c69c839f0ac611b40368fba80df1a146ab406d8002333c3b587ad0475016669c806d1aae12ec17d82ff097e01bc687807d199a122c239838b19ca0b0414e8ba107560eb46a1805918d101f60368d570d0a01f46a1406f80da01bc2bb80871aad01be0368d5700de021e3428d4280df1a9c352854f1f7e3dda036c03d0d4a1a8c2c08f89199a01b46a18709057e19cc672846d00ce01bc04382d9204d021e14a8d39007a00046678d0f0a9240fc0a08cb480df01b46a18d390b02394c35386a500e63efc634854f075a343a036c58100da3944634406d9f12333401e8d390002333c01881d300b60edc04386f701961c242c38ce5052a484a01ec06d19f200f415f8d570d1234e201ec03d1a7101b60368c69030a350c03781670286347c3df8001199e33e4018868d1aaa156468783af0aa6352c1c5812d199a016c023418580de059c0a18d1f0f7e33e40008ccf00da31a40e780310a9a153c6aa8d0f0a8e1c8c3af914d1a71050e003806f02ce01b467c8001199e1a9c18086a505ea0bfc0a18d430af214cc2a6854f0a964a8c6aa93011a96088413782151531050e1ba806f0d4a12ec17d86a305fe12fc0a187c90575050e03782b51fc501be14a8cf90002333c0368c69039e0bec17f8ce505720adc7c48d1f1f8a1cb47f590f11a7101b667c8001199e0c0425d82fb05fe12fc0e4818500da01c4039806f193608f46728d1f199a0adc11582970286355c2488479160d06160c28ce51ede1a9425d86a3097e07843e4848683c334e468f81b103c233e43cd86891aad078668f8d3919f2000466782f509760bfc25f8ccd091211c409f8cb5051209b45b641b1800e059c35386a5073e0e4c6a18d0f0af2153c29941859a7200046678cf9039204e466681851a3e40e46ca87271f0205d20c2c2fb05fe064415b8587199a064469c8001199e33e40e484bb097e355c24584730fa207cc7d841758002333c1cc839f072634b46a18d0f20fa43cc64181751a95050e00086a50d46285c8c881b081f7000466780fb039233e207dc001199e072c0a18c6880cb10bc787406382a6118c232804f0ab2100c1b7403785fa0bcc14440259d0e48d435f401f800e155c87b401797aa30945bb8199183d001e032801700ca0d0c00f8025006e001c24e914f120d00de01b818500c60094109832b064e019432a80fb023204b494284c7117d03ee0c2806304260cac193806501f6131c867892e81f700dc07d864d06561954031806504fe13fc3c98f1b1e2e078445e80c503d90786109832705a506160128343229d03ee3268185003e0cac32a88b901f6225a0ebcec31e323e3a0c2c025068a04b424640fb80ca084c195830708664b82031c01f00c5037e18392e0818b0b5c7a54025803e0094031c007101d00960128063006e1264032403786560194109827f20f61fb43b9801f064e14a428184cb084e037c01b818480c70cac032821304fe41ec3f68773003e243402fc4a1006b10cc2814025803e084c195832700ca00d448684a1219e009201ac6530655007e15580fb03ae007a012c32b0ca624ca00fc4f706ae009400f80c500ca0d1c1a4805f03c24a6403180351c01075e15580fb00ca084c195827f068a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e627491ca836b000413c416b860206d206bc4f51f160bd4155409582ce132406b816b012a29947ed863d148a28ac19282cd060e0ce43a58f1b230a298204ac16b02ce0fcc2e591cf072604f418e8115012a291c52a8a2d14e210cc25080de812b059c0b583f3072604f418e8115072a29445218094872b02ec217816b02ce0fcc1c9813d0946129c19290cf230a1c5c08681d10e021bc40d684210142038c12a83a114110e4e0b580d71496074412a8a0e851704340d6416b898e059c6fe831d23ae04545248a7904aa28348d7908114da08740eb8a1e81af132406b8a45064a12648678a6081af131c06b816b14f20cc42638499219e29b211dcee91f1a4b6a11cc7a50e9505ae0b38169863a045636d86bc81af059c2e591cf063a045484991d71ec61b6c31281670b9611b4252849902d20cc432992db219e3b4c3f487ed016602dc7a686ef0ee6496c3498ee907363f442b1842701ae1dac3d6823b0b1a141c29b8d6c82d312645288325219e29c20b3c4cb098e29dc95c810d149e46bc12a8a1282cb080491c4027847213fa00ac0150516059c00a8165004e0bbc18f85a70b9a173c127888b11020c2c26886b10fc21bcc19c82c3059a0e5443b40278b4e17342e78027049e2202013c16902d6009c18c8302804f1a8c01383cd049e222c18584d104ae1ac441b87e10b2e1bcc947921682cb059400a4167802a059c0b2828b86324aba0b2c3f311e605a40b285a70b9e23542688319043e028414583d10fb90a2e0b581650d621aac1878625234e226a0b3c167002907e619b830282cf095c0b2831902ce0c2c183821d109e22b416d839482cf05a40b28319043e02bc95785a7043a07e414590cd0666059c1618395078d059e0b390e9078a1d3449389631e3e0e4a145c1f90b4e0a2c417832706721d3478f882910220e4e2689240851707e42d382c3105e0e641c987e71e3e0a2c414439983f220bc272882287270b0c83d864d07260b24400428b82d6059435692410c4a13441458398878b0f1487441f982ce05a40fc421d863608721f9c0150636173495743f18db6173484943918282118a00ac015106a095c1c843d18ee2424446c43cd864e0c8c44743cb89264a120fcc33703f10f1e16682c911250d6e16a835a872b05ac0b28394878b1d2c78d8f1705690f0616283a7861645f435741c189960c2c16681c10ee90e8e7a892d6871b132c39c4345823e0d1215ad10d1ece4282151c49d03dd07e62f8823e8187132c27f402389ca1b1200ac1f905b6005200ed0c9082900560fc82a30586059c0b4801510ba216c3f9885910d20c8427383070672093c3a588571e363c5c0ac8d49016621cc19b823c802b09540fc82a30282148400a85310046226c45b88eb100e064c473801d0186190c323831d09ba424c8a78ffd02a5030e7ed90bb1fae0ad446f401d854622dc0fc88071136064c473816702ca05140fa81410276148400a8531004619ec1d182ef003a13740a980b10186191c8eb40c38a4e14c48a7843d06ba10341c684f50ce90076475889b0a42059c00e8531004623cc32186dd0c5a3f6c36783370b2e241443c80c31ce238121d1d0cd07450a8e16c81f8841f10bc15141f982d6485c9488139012207e410782192529083e12a886110b60b2443484a108663a243058e9683f34a442938165027e14c40b5885d03f222dc1d18807029243341778337051219d447c889b09e6083a1d1c24b10f107e6948813902ce05ac0b281f9057a086440383350c9a21e405c8ed311f106b626e81ac873f38d410a8e9c841f195418682c70e8e083c71b439d894243521ccc62d11390e5e21a9188872b0a2408891b88727059c0b58e4e8723094c42e438d8a4e00747bb848c8717139c27984f1186d0e262dc83890dae12bc25c8f5705e616921c4c2ef05f23d5c25985a4870306c4374437f8cd608b200fc3330402090c18c830304c6099400f80a5015600a21bec5f10db10dee31e8df286b7067474743599ab635646b180db1b610d5e03289ec869f090c0bb823c869303bc6c14347823e0b1c32c83290f410d1624a9074868744240ab432b84ba0b5c14642ff8d3a133c37542fb89d210b41bb842485eb082496f42d389ba03fc0a94035892e00d2160c54d1eb10afe03a82b99ed2019215ac49d1df90abe27081ee855719ac332806c853b139c8b54115863a137408a90ca853317548b6429789ca131c376907684ff124c21c84fd04df1f3422c401f840208f479d801f043d08b627a86d0845718b416687ca8427023c0458028840715ec7ab859f00dd07be26384fe83db0bfc35082f500020a2432441eb809e3a1c1b985590d7d041e2d0809b07d1001e003810683c3001c94e41d3800e49320e7c0070e9107260039160838b001c3f541b9800e40da0dac007234106c60039186830b001c7804177800e43da0bac007211905ce00391528287001c86c413d800e141207dc00721c5039600390d6810f001c101407d800e3eda039c0071f2d01be0038f9080db001c2994029800e00a2035c0731ca901a6379805d858a417202cc6a5096a1a8425f86430c8a1564231403f8c8a0aa423140278cf6009a01eca8b017625ea013c001199e016468f805d1a86009c07d8cb500d2343c2a48d39072603943ab8fa7007a33940358fbb201211b40368d56807b) (ReplayFast.packedGroup 6 0x4154091870d0e0a03dc65344c189820b0c16482d11196214c12e812d1062086486380b91121130627d82e288f711ac23d849185c6138c273881688f70b24166889511661b6c7b6446b81a608ac4aa8951063a23a42358491059a11ec452449185c6139c40f447b863a0cec1a082c30592230412e802d02160a3440f89410c4a139c292446b89921242115c22b129a11ec40f433d8642009a115c33d09820cf423d822b10110cd620c88da84570cf4115846b05860b24401866f066a04b483987fc88d711ac29084e309fa1d343a88f1f0ee60e342818625086210cc48b892d23da240227ec30b09ea44b412784fd0cde22ea27ec37d110508ae26585150a22142c316822b059a1dd41d386630fb61f7c3a286ef0ee61eac34d850304ae10cc2c6433d867a2092251c66f06f90cf627e8935094623b41858325017603f40ac88a91e360cf227ec8ed0616209419280fd11520b34799877489f7138c49e44cd86820cfc0a484e720a9130623d88308923045448f447b89ce14ba22bc4e30841034e06982e591da209407e832511520c1c172833d8e96483a172c82511da0c9429340d388f6034c409821b91ae086c25b8916843710bc48b40d388f6138410d84310992034c08681eb06760d0419f84fd1a0233fc82440d389920cec19f80d30359086e172821b09c2130434e833d11ae10c41a0833f09fa20243c981490e610cf62708341067a030c17187930f2a1e0c78f925b0d060e3210dc45705ca1304490849101fa2094266814909da135c10d44918d3a0cec1a0833f104a052427687430ee212441fc44cd8142028c0a9831910d51246215893488af0b94085810d08ae250c24888a888af043408584cd01e21304270852f1036138419d834108ae1dfc3ca843109f5133648d8491113d0b9619d83411246256421884e109920b94078810d2022251a172c95909921384218833b067e133427e87950ede0fe4051886f0632054c26b894705ca20aa266c95909921384218833b067e034a260c4cb09a22482247c48f12861334490448f898e132448d447d885224e210dc943043622a223dc47d091e138423d852f08f6123c47a8325096b24e421784c088f711ec0e88505101111ee23d881b091e11ec41584cb101212d43fe8f7f0a0911ee247852b128e0b96263814909c20b94175850d08f61e4a286c50d09f90b9626382e48a570524270852a8a5f0524295c33f06821a7426586eb0f2a030a247c959091e20940a4852b1286086c275452b83a223b412a886a8a4f3c6c8c289348923133c25a448f89da209210dc69d06760d0419f84cf0c62086a23ec47d11da05a4248895e88fb0c74247880908fa045447d447d867a10b423e45259ad213fa247c491063a123c19290cf02d224f2247c11510610ba617187950d064952172c4e1091d0b8e1a0833f09fe0ba43c982e505c61cc2290c4cb06160ba21d1c4cb07461dd2174c341067e009c17482eb20a9147e21788168a1b10bc49c45098be248820f5c31d09ba07ac0d680531ebe0dcc2aa83cc89d703f4454448f86820cfc82a40d38142034c1fc447d88fa0ba4247447d8d3e0d0419e833f09d6194c3c2445f91b60d0419e833f08fa02ec27882eb08bd141e40684b71201141612a87f4898320ac23e8938897720c449e84b7864a11f225ac33b068241dc3188fac88fb02ec23e44ad86ca437a248c327091f0d0419e84eb0ca6476c7d9448784ba0b5c851447d867a0cfc2788f71230911ee78d9185127111ce18590e888e33c6c38c874b0fda43a4344907a88df0c2c34e814906820cfc398874b0faa43a4347873888bf117c3a1446b86760d0431584cf1f5a44da234c6590652047c7c9442d885a1e1c96d446586160c94974421b9be212b20dac21b0369045e4258117062a47dc10d828888c3086c0584459a39e18f48d6445384020bc413182211e76013401444518666067411f83c505fa0b0c855444f817605547b48ee88107107c2538082889b13440f44441867e0d04375443f86663c9a216c4a50946194c23d439786ba134c08690ad072e391c220843f01f6029c109858f07ad1096193830b25d6132c19c86890d1e38a495f44238a06140427284e7093a27ca20fc32f085e177c71e40d7899207a200ac01501ad0e0600a83808427005410942ab802a0aaa101c0150405007e00a801e800f005400341e1802a07820e9c01503a5073e00a81ce839300540e441b1802a06c20bac01502e905ce00a8172828700540a1413d802a04f207dc01501f5039600a80e4856700543c84073802a01ca037c01500dd01b600a806c80530054014428385661aea02ac0550505106e1ed8278872f0e5c25e88a6850f132407541df9d820a1c77383af1b39071e0ef87ef1c5e071c72e441989960192203cf171e3613cc20381568827132c77a9076881738a496d4407a0c21b0a202c13f03590fde526896f01d628ca1fac6110b3e184a1f9c26321490f4627a843d081a453a1e6c31d25790a0e1418f62806700cc3ac43c78b16021424f8d9e87430b34013439b89ea0e6a14fc307053d0e5e269839683db1a940f6434586520d12077c3a101dd0e6e096922a87131b6c1c4437d866e0df2016c31700590e6626c92dc872b15347e9416b85f205aa083c405020d08162e18204853f0b1414f4393862a47fa180c2f7256d)) (q (ReplayFast.packedGroup 6 0x1c5c78d86f10e9648542ec922121f62eda158c18504ae0c6428f816509960ac428292cb091e14043c9879f1e361bcc212850c88d7144c76942b18996080435183370be2070c1818f4501660ac41be84df091e44a42809269043e1e544b9817908d50ac6158861f0cf1061628f816517da06145e9451f88de14ec28f824f1686268426592ef1665147e5f68b1713a20a743898f1b1e3e1e4c5f689d109ce132c28f925f0a0114ee547824f157914e614e8f1b0f26139c26480568a6f262c05d8ad88a6b48844b9453382ea4572298c595000e439a28ac4e70a2914be2f88337040244a46fa41858862061455e85250a57139c4e841858862132c10089d109ce14043c987951e363c5c78f877516c60c642958bf11b560612295d02f172e47a45ee452780ca3da48f4451f9efe074428f4525899614047a8878c8a4301d45ee451f96c641dc5f245178caa2ab228ac4e313d112de25b910088bf117c4fc4513984619545d5451189ce1bd414e44eb9e3613ac4c5450d93f24614619450b8d4a3b7a282c327064a27e2006c7b50a090016002800c8a0f001436f4505800a145a27ec005205513ee00286e289f3093c59444eb95d601d456c44cd80ea2ec225dc4cf0c621aca25bc0b901762cca0c2c185172d11f6032847c896b02bc4ae4491a46e1dec761448f885e10c4608447d8a0213946194083885e020a23dc00506220cc426585011c7a1e4c3ca8f1b1e2e3c7c03a86c325a61ac430a85670a7e16ac3d1446f84aa281a235ce771361117e32a89c088a73c5c4ad444d82ea114a220c5df22f510763768774880b38c47a882a2871305cc121437b87fe1092061c74b0f261f5419c80c30d1e0e321b5c655053d0d7616683c4848f097416a90aa830b08041998e33147a465c12381a902e905de18c817922aa08040c08f3102160b6c147828905ee097c1308553147a05dc0c2434189aa01cc35b413d9e7e04f47b7433f8886188a19dc5e907110b9634086ae800b001417242e9813600a2124c21b0c8d001e04691d3011200a2002c005000e092426384f911c2206c25b892c8493001400382e904924bbc24e892c84570c740d682d3021200a2029c31d00a60dac11581ac866b04ac05682e3826606b2143c08b080a02b605380ad0051080e3648202843715342a583cc801703343c4400780160014003821b11ea0c9c25a421b800a002c143800709ca135c250810d229e06b4050833505c6086c1ae88d10a0e240427c92ee85c713941714335901a47241718812800f001c143c287021a06b405084a10932242c40f84e705c6034c48f42e386760cfc264843107f20a2e0668500850f12644a840078516453c1b284d7021a47241718007023204ac093812d00520a1c49488cb099210c40754287887a043426b86a309ea130c04d81ad1246231c23e828685c7043426b833b067e204c4158809106213241bd81ad07361ff4050880308620c1c896877707f10a2e250914f1fb61564086890f122606b41458db2800f043426b91c9000e23ec49484310975001e8a78fdb0ab21a8c27a845b1ff63c1c33282ab070a0f9c00384c10c85057631683a68017002c2658005066a0d040a4841d08be10cc0ae82e2883b139c265846e86830cd4265883110120d0424c881e86833f6c1cd862510060b241d343358492139c34e84cb02921104389833f06821cc43c98335072f139c265832524e9057646880d3886a0e5a005c0050932002c27284cb0d3a0d0419f881f02920cc439886eb0f261f9c38985010d8a0574886400b800a002c06982e9893a2382069c0d30292092624e881a81a70c2c19384e509961a741a085110a16144c19f87310dd61e4c3ea87e7049e113420c86b10d8a09542f187b10b6d002e7ed862509ca132c34e8341067e002c40481490e621e4c19a400b89ca132c34e8341067e1ce43ea800b04aa1cc40e881490fe9002e27284cb0d3a0d0419f87d50fbe1cc43b98149089a204a002c0050492002c06942e38862235a005c4cb09ca13fc3cf86f3084a002a0f7c4d71e41057620e893080a7014c3a990650799034e06980050492002e40483310015034e12480050d3e034c193815d05c607bc086847b10350b8e40f8941099a132448f81d104aa219a0f7c327096a11ac26e800903de0b8c3fe83070a3e4b82171c4e505c6132419382e9060e43a48bd874b0ea23c6c3b9910d0a06107448b91c908662402235c69f103611ac26641ef864e1a7c0f784cd08d6002416682e888d7123c8d7825510c90ba686788a083df206c00482cd0ff90576272833b0682131c0f782e902b90926002824909d60b34476424991da03f44548307104a0cc419c874b1e3601d449a422b9d0e0f32002c0d3045600144ac894d12be23b427a83f10db642bc43582491111001600284c708d6238440d832508f7433c496446b88d6001426480d3045611ec248892909831b6c84990bb0b7201cc1bfc5ed06fd124623580d3045611ec248828b8d420f441454491906224f40c688fa88f724e447a818d1055001623580d3045600144b288f508f60b8c271893888f70b0c16482cd118e457c457400586820cfc00288090292139c82a82eb0017433c46d400989ba0dea002c46b08f6130424882c3059209a4085800522be200a002c0d3001600240028341067e05242738325250a) (ReplayFast.packedGroup 6 0x4b6489689ff0646271c2b189a6803f0c6400f80df098a132c264829b03a204347ed815300b20dec1de846b16e2020c57a446ba432093c3a58b251e3601d21ded14f03a245247ed855906de0294275810d063208041de8b7116f202ec3198ed302e61954894833316a50ef62728307059a48648bd874b0bb23c6c78b8137221a01d46a483bd01662e9c1c3814686f713944d689db060e0b3490c808322f61d2c4cd85d91e2e08046a4850513750a6e06f84c7003e0a6c1bd916f235e04fc05784e502ca03242358b7d01062be2235c307059a093c92c8b3108e201d21bdc4c9098e2dcc60d9219049e1d2c5938f170ac64b0a14dc4c709960c6428f89f1015e175479d829681bf007c18c80df229e135c0e8810d1fb60d2c0a9805901420dec15f829b0ae20afc90c824f0ea22c943b981e885370afc8a4855906de10f4272831904020a6c5b8843103d24aec93487930f3e17640598f17229604dc3798481077241a425b83871d150a6e100843d09ca0c1c1669219038245ec3a5829b0bb2452c09b863309720e0c03685b90b490dee193837b0f2a1e7c3b786f325b226b43c489ae86f7035c03289da81bf007c19384e506f6037c15f81650afa2bdc2358b7c8afb0c1c166824f004e15ee24e8b3081bf059406f853d849e26721bdc32709ca0dec15f85490f261e543cf8f1b1e2e3c7c379829d0d86119425b853d0ac6486457b453da5b22e0225bc32725b235245aa437b86f615ec03287930f3e3c5c37980df0a7a158c25b405d860e017225bc32725b212da29ec53d13e1037e06f82968af70c9c2728549135e15de3cf86f325b1037e217841f1326127406f453d893a14f21bdc37b09ca10642a444eb825613aa14dc32704020afc60981e90f261e7c7b98f1b1e2e1bcc1998f0d0d860ce414d8bb28ae3093c57b4297933e020c4f3401f86320a5c2b8914f09ae074408691491fb615640a9805906de007c26584c917ae2f3c319808301762c44769820102e61954894857386662e4200fc53309ca0afc28087931e363c5c14e910d0d86352458980b30c9a2e4c8a3801e8ae30c642b884cb098e4aa45f480af0baa3cec5ed8083162915c614b82bf066213942b784ff21de14a43ca80b91e3e2d7c58986550eea2e4c2b18be08adf0afc2b4456d82a605de05281768ad312745ed429786320a5c8a784d703a204341a589cb02a613240f480a10f2a1dbc3c489cc852f26ac4e78521098e0a5c86a89d51372158c2b2c997010627322b1c31904020ccc28585cd043a0f342ad86468abf173479d455da0ee2f822abc09f0455145e26385168a9730bc5c1849d060e0e822a4c0d709fe151e24e8c0e8a8b0294014454389961324613437586ea1232140cb0b15fa0b14140454197ae2f4483b8b5c8a7f05e410e453da5d6278c4da843101bd14ee2e683cc8a6f27b400580648a6b2c9c0418c0e843f080410f4533885e10c45e74521893a273a28fc4c70992277228bc4c91839144e12789a689f34afc3f6877303d2019453044f1840213d419b85f106fa1994335853289d7049c01444cd9a9219541638e18896f35244d4448f870a122223ec49d17d111ee18c8da688df18948eb446b8172117e24e90ee86bb03241ac4271836244ca0d0c19d05b2489a0c2c18517da01a44fa81a104aa2b9a0d0c4dd063a03f45c385cd07e21afc6229219049e1d2c5a18f17043a3cec361804d1ec619549128bb6830b09c40d0818500d20c7408a835d08be0c9c12a825715b2262c29b8a0f219e3b4c250847b23022b2222fc31d022a0954575435d84e211ba158c49d15bd09c603481a1030a0c6c08a816503a212dc2788271098e127486382b084e327bc59d81d7185106860c2827103420d74264825515a50d7624786c108fa1e4c12a84ea8343061413880690b9a0c6c36083cd09f23cec247825706ba13240d08c1113be29942f580bb244211aa1aec2010d8211f495d87930bb23c6c78b9129257e352419984cd0a6a117a0d0c31b0b9a3cec10e804d0992144c4ef92b300e63d8c5ba81a1060e0d7227cc6c1091e12dc27c9269056113e626484f884e3061428b848f04aa2b4c4c5853704e1145e03483f11846132461992ef13f1144e26384c9182d0616034831d030a04545f889d106622f7486792830942034c5e3418580d22f4c0c28abd0a262fc406b87931e3614844e84513814610c426486db212627442d384e70a021e543b790db17b9061618e83f10b9a2fc41e680d70f263c6c78b8d49172e274488691f3232a428436180b302322c5c2ec864d018a481c1008f3682ef02ac014400582463f740024069830a2fbc12a8ae9049e2d1412b8a7d0a26311c0348bb9244a27da034c18517de144c6238c4304ae29f41278b4504aa2ba40b289f7184205dc06b8b890f3e0c1c0344513830a2fbc621825515d2093c5a28201038602cc0b289f71842123c138450d97e219545cb446f88de14ea282c333225113c65f8824f168d11ee28b8aea856327a44d0841f13f1061628f8229030a13c45f688e5157a27445ee82b1259610bc23d8bf089e309544c58ae715b2132c97742b197da2af44e88bdd04a6292c21780bb09960cdc20c92970f261e5408c8f1b1e3e47a43ba8b9716c60b5c0ce884c830b147c0b281850616095c1588a7b13ea307c19280fd170e30c427880bb230a))) (q (q (ReplayFast.packedGroup 6 0x6ae16d915a8103051c04082db035507e6351820103f1088e19292d8810f08941118051010d00de2739266801b00341f88036840b07d416e41838256049c0bb82e2818b170428d83cc806f003427a8319006e135c8a481d1229e04347ed829b06c6054c05284eb1ff63c1c7e9838506a100de00683190306031427880371836032410282cb00ca09f428084310a8d09f6273827c840b191460d84f50a4215a41cb8533040a02ec6ff82350c063db201bc00d090e0c6427880c51836060c01b820484fb12744f342058a4215a415c8280818b060c00680af235e45bc085813f0516031410284a106b213d421a8603046a230a102c0af258e02bc13e87cf0b9e059427a8603096a45cc10282f904ae093c36c82ab02f649da13ec645178a0e5c21a8e8c818b003414591af021202bc07f8059027e042c099916f0b9e136c0c184f51eda09f406284270866105446184bd091d03167b680af018a10d425088c2858b127458a427d9b96036c6c041b59bbe036c6d64183801a0c640c184f1036a09f460d82c505971e4c3ca8f1b1e3e0b2c127846a85970a749778b37226e2cc213ecc1b058a1e4c3ca8f1b1e3e09f4165829d163642a457942cb93561dd44ea427d85860c640858487050227544e782cb0c561aac0bc85a704f90a0614e8b1323d22bfa0dac0af235e0a2c09f8d5c830711c418c800d08ca13c40c184f5019211ec60d82c5050208d43378f6d025a428c0da85fb057a0bf413181a306ad11ee05791af027e4962238c319001a1194278818322de11c2140c7950f3e3c7c379824f050111c660d82c50f2a1e7c78f86f3036a093c16c828188d611cc140446b933e44dc4d24465830619141cb800d063213c40648e95028a368406a8e04883f05e478a4183801a0c642788183006f042c7bf8c1b063206d40bc82db12ae00dc1448fe50aa60882162c50309fe019421884e713b506d612b824f12d64bbc50e4183863200347bf84f10192111429985030f2e1bbc0da81831d1210dc6fc914701a205dc6e34183888a042c18c864d0cca19ac8de86970d3205d417e86250b1242e461f81831e120aac2f485a507ce14b4307843701160e141e941b59efe0c6400684f1019206d409d8145058a0d448a384371aed06d67bf85330a061e5c3778319001a13c4064810b0c9a1994335869702ea189420f86cb028a392c0da8d5c883f03240a28da301aa381a1dec625074d0e5e7eb8b670c562d821bdc3270f2647443cf435782ee089214dc29b229d0d4618c810b088a15b2162c4b11e8d07be86f82a903dd0a6e8218fda84fb0a2413e828e80b30164014428b82ca032213dc00104f50916219842f18050606219843117f9033e2178431182903166ce8e01019e374202cc0871fe9015602281ac803f15745ed400d803e3dfc00680550996132428b8009184d015600f8f7f001a0314222810b00b210f48a784d722923f6c004884b231e18dc36e80a5042600a427590e5070a451c0a382d700aa19d48c5857501020f540e380b3084e49a45284059803e003402c8f7f018a139c5ec84310a021e4c78d829d163a1e5478f8beb03022fdc71882df230a2f8a0c0c6a11c660a6a02cc01f001a031402c92ef049e2ce202cc01f088a016400680c525de095c53840c593ae144c4eb844500b202ae12b8978801b007c222810b1efe0c6400684c5099613240a980a5015600a4062824503024aa2122c10b087a00248c79147182619349004181803e3dfc00684c9098e14d400f8f7f001a111402c82571bf9031626484cb0a3e00244f1400d803e11140858f7f001a10f48a784d722923f6c004884b231e18dc36e80a5042600a427590e5228e0e140a3864d05ae015433a918b0aea02040e380b309f23b4c4b7400d803e00340c082bf066213942b784ff21de4a142948793017204643268f17162603140f4cd49172506067bf89cb03d21e4c78b810b063235244dc825d05ae0cac8ef81ed1c661592006c181001a0afc272801f1efe15243c98f1b1e2e0a746a48b0504ba0b5c23d82571439060600682bf09ca007c7bf81810a920afc3c987950f3e3c6c78b8f1f0de63c3436181190c9a11940628d491765060600682bf09ca007c7bf81810f2615220c0c4450d4238cc02c8f171e36139415a8ee5026d0036006801e80b308040c0400d9efe0a2c3cf86f3001a0164212824f134901663c98f17257e19342228201052e01640c0cf31048a06042a24297825a0312006cf7f0516111408586a90d4206b405080a5015600a416284e5064e0a2c3c98f170d8a4afc3ca876f041a0a5c29e841f1336159c20f878921b6176c3fc83510b6a193c00642c59c66091402c428b81ae49748a2424585b605e4044824480b31e4c78b82572549007e00f805909920a2c0e88bd913ca2dec19292d90e9646cc60a428b898e132c28b8c4117d6093c14c8b4080b3007c18c8059229e135c0e8810d0696054c050835709ce0b145ec853317c60a2c3c442c589ce4bbc60a8b8308620c1c9348501049e02cc3cf8b3904ae1bcc1008a7121d2179c1628bb486af14dc4f24059803e016206fc7d50fbe3c6c3b9839680b3016427380df16d22fac15187930f2a3c6c78f829d20ee2c745fb856305372e748f48be281bf0164273832525de152a02cc35713ae26dc18389f30f2a1e7c78f86f3226e) (ReplayFast.packedGroup 6 0x1bcc1c6912d0c4a4b9c4ca410589960b944d3830b0d52267c23584050fc2138437989a1225a121c4ca404b809604140c78499094212745a28b23167e0d5c2388287169a0afc59b428789ea1a8c21e8357088a135c42590ad001a0064261836505d1063e0c781a5893206120c7c009058a0ad40048445062e128424e8b21031e499408581ad23ae09b40568435050e051c31a914705ae0d4433a418f893a00240bcd2ef166104164d28499093a2684004899e8097012c0d2810508c205e426384c9094a0614234818f24ca3dfc203418f8b4200b4581417988c2063c1929285062e042c0c2859f023e2c3416b825720822a4c0bc8a24831f11841929285031e0fc40c2811f08dd118658b84610f264b5c15784c9162a168458844619e363c5c82292db15fe063c58e41a5932e26944d081a508c2167c4d383f10b81118626484c7133616844cf41a5864212e40c789948097170c025810588c22c6a025c5cf064a0ad40048317088a042c26e81ad001a2a4c082846f04ba0b5c195804b211618d40d284c7080f095454641a589ce13fc80287930bb2101c0d181a50052050c02a81e088df09545434105a1aa041423792648b9f0ad40048b15163a131c19885c5817a43ba2e1c997001a170612a897a8b6f126458b4461864a16da144c2d704ba0c5c08581ad205e0a24025809908c116fe8678af68b6f433c59b45b58996131c59f45a9932e139c58a8b1b24ae10122d2c17f25251436329850c8b3f12642cf43e787ce2e422d1c43125c9109624c84248b430c5c2d04105859204122d0c63d23ad167e32985288b3710bc5d945138616144a1a3c3470e7648c214bc64b052d0eae1d2859a8027004c0078130874b0e941d583ac874b0e941d883b31b11166e96a8d9682df26340b789b28723050491783908a5b2e1475244d58ba618e41e642b785f20bf416c82b6895f0c1c32a92230e6641ea254c4d50c6612fa251c4eb2191114e1a0858304810b2e1658bf48207098c08190028703127c5e4433b9f4207ea170c6db06760e04170437f86623c6c78b910d23e602cc08c90bf0d8e0dfa165c1d717bd05be0b78974852f3e8484e84168363136416b825d03624b048b382cb06b506c618b83370c7606c2101c64d052d06c631a81b1039e3a3c17a81a901c906c626c820305ea06c219fc2cd0b350b2e2df85d10361005619b84f508a61b642fa85f3059603942e8833f0029114e18e84dd0cca19ac101801505ea1744165437f866614b2028c31d09ba42640284341867644cc85784af00dd08e611c833885c30cec36d834100e617142cf8142856b1b6c1bf84a8831f0cec36d84a30daa19b40c7410f88a60ad2080c101021e00a2150c2a105c20d0a2cfc1b12079166e1688a308b1b18b4187840a8b0f19541a68e8289d313a48594585859e42522c0cd7924310eb67598ed7075a36622bfcfc304810d26962815f069115467b7824085231544148457d863207e22b8c34517a115be265924089471b6c19d84a3070314641c0444f885e113a0c7c6670362050c0c743818bda0e022b6c20700510fb63ea83ed0fb509c619d86db04e217147ab4569895e0df22b2d0db1725158e0e58e5a8abf081c29a41d3833a0c742f382410a7a08240e9455d85fa0bcc146454b83aa2a22212c65323f90b96185832709ca4bac21280c30e9a3c5c78f82e5257d12de25b912c8a9308241f445478bf607822a2c0e50521149621885248a7b17bc8f74537833a07da15acf171e3647cc15a8119236d14d61998fb88a5b06747f785e6834f00040d3451386122bc2282c6db084113e67b99016820b04146a44429885200ea278c351241512b6188840483ab13240ea445989aa12b2117c4e3045d0f4618b8458850b1a8c1e8422f899208ba13fc4e104fd018e25e806284f70a1413d41a18666068219ac2db12ad0abe24982ae84db049c19a411785fa045a0dbc26d036d0b8e19282e2898b0c6c2af44b3801a061222ec2010bcd0d6e199835a85a70c74169427f898e09fa1a1c3250685018e2598062826f139409b41b7836e117225fc31b0b9a1afa25cc323064e0c944d344b79e22352225ac4cb096912a636d833b095112d6185802689530c5c25180e509621ae42e281430556188a251c31701ca1aea0e9c1d300e617ec1e643e797361e34553420b89c6139c4e641d58a4a1e342d984a90f5d06fe1258aba831f0c5c31d86b88077139401d405587ce082a028c18f00a201340d64043808601520d3c201034d06f60de8e65037e36020dec1d503791136334922683b307640e58e5c81b3487c07080d91acd09967ab86b909aa434a0d3c1a704ca0c0a024c1a90091099613281a908990586351816088f712bc7ff423589ea08d2231c42f08662952024c67105790116024804508c50fce7b787e3057904be0bb814b008f04bc1f940318062011a133c30308f6099c245448f9ef61232240c4811ace036c6da448181aa03446b041bd837a35ca23dc4bf0c420c0a238c4cb09922cb2232c59524650eae1db83ab1b0908962178433178502f605e8225139902f605d80bd132d108627a90ae86af044479e43518b0215d41ea42e3864e0c844e342cb89b2078215cc4e307b610a42104015839e0052145c2b321910a0627a84a284fb0afc5ed422581722c4a054c4310a21016602c80a90051)) (q (ReplayFast.packedGroup 6 0xb5c16182291b46385c713805b01ce000c38180cb0e16012c090854b229d048633b80691dfe047c23c8ed11dca0654739404b8dba389c025812081cb003c0a080e5031a212c26b82e883db084c29381bc806f10bc05d8036837b12745ca418d801e004c2b682d712d2027604e84e709fe1e4c3ca8f1b1e3e095c0c5c21301ef433c8f482df172a38c45cd40e58026003c16b82c301c9012e2708e2712d2012c08f84ff0a06132c2cd40e580d212642708969009613fc28184a5099611a42cd404b89c21e4c78d9045009603061298aa6813b4a7c0c6821080970c9425a85628027003c0a0813b05ae0b0c0b3801300960274060849900d23f6c31280e502ce03dc07dca51057e291a07bc16725de28e41d38a6e81cb25bc4b683a712ed03060b380e5039e4bbc060409da5a2059c1348da31c2e389c27f805b01ce00bc3c9879f01ee3c6c379870303161c2c09090ed06520354877404b837a10840254013801e050436e81bd0026212c0258367229e3f6c143804f2085004e00786dd066e06f42f88167062a050409d82d701ca126403484f506fa19ac07d81cf00260b0418082910269004e04e8241016601e40099268839f1274524409d813a187207dc49900d21b7427a837d0cd619942f88ee51b7e122425884bd02a6006407d91710556073c305854f0821073e07d81670c1e10d42048bc501de4bbc52a41bd862a050416b82c3037a073c26b8287087a018c0b041cf82ce25a427384ff0f2a1e7c78f86f324a643a42398309142506f60b38069047a13fc3c9879f1e361bcc0c5c18b146641144b7418b92d243a4822815f86122812098cee5205215e41ea40e5893a25c2007c10b001e051c07281ad07263cd417b82fd23d50396350831504ba28842af908b045502768fd824080f73b940af90288027109c1ea8462801f042c0a3809d001e212c8fb81171e6a0bdc8f5400f813a039436e810b028e004c0958131062a06f400782f700f504c60858147002604ac222809d0262212c8fb914f015a0bdc0278fcb0a2104c60858147002604ac072810b0dba0c5409882f7062a039436e810b013a04c417e8167028e04648f5818b01663f0c2ec921b084e0fdc94b92bb12f104c61c991f52492120203dc00f20520bf42f7818a8027042c0a3809d062a004c8fa82f704be01ea04ec25d06660c5407286dd02163d041c991f723be07b432091bd0a6a489c04e848082030974510855f020103960e78337021606b426e839305fa0984072407b802604c48fa926f00f6411a0e7c10b051d039689485f50be6073c072928103c1003e8fa828d24e2003c814418b8c3a090c28c92712492062a2a3d1290bde17ac2a343e7a1de431c19483e6851f17c419b8315051e16a41c991df23ee054c7ac85688b530bf41809129109649c2147c5f1066e0cac147855d038618749248e1c81830304523454ba0b2152a2d2c4c7055e10e46b445a38d76182435f457b893a2f422b6c25304ae134e24e8aba86cf17c426984f51f16199433580fb22e20aac31f83671eb5158e5588253147d138e271823d050226f2153c119054d145615f8aa8869306bc0e58d9c847b138428a415f8b06123209ac3370d92199411e40efa58a0d240af80ef026908f60b5861c83b307646b841c984a62aea03ec53d062a136411e82430bd601f431f81c88a97158c6d145118ada479226cc2fd0b4a05aa238c3170b96475c26c863b0c6a05cc17a860f0b22078216ac2d5240911be08f8e2488d713242cf4461939e275c2638424850b0a1486a8ab0884713242188422880f12845634351930e020c4c8408181020612060c49d185a0b9406041bf893a2b5a040c351010206fc2038105001249ec2998510837f0204082840725520034931849d037d101e0069272810302040c24351849e0412040c105049e020219ac4a115890a1624e8ae282c7127457240c1893a30ba040c163020a020419a86dd050a0d5c19680c901820bb405c822525e503069318e07099603045f0428583ae4a7c14243358b42075c2638285893a498a0ebcbdb03ae2faa040c163020a0a1404042ed89422f2a142c2851095020615a929f0101084e5f08bdb095a2ae2040c3fd09b60c540649263178a1114085848702a6029c05684eb04260e14040914682c704140b18184859312744c441638592058c4ea831509b6042c006815313020bb48a780d3050a10244e486dd044a128477042ed8622273c105840482c7058c164c00d24d5058e2e591cf056a273c4eb8521098e058c15a89d70bbe273210ac4cb098e27c2108c4cb098e30b20c7c1af042a3b62082c03d15e600f40828a85096612644c983250b7d041601e825515e5030e15f8b1280971264034403d809604140c7803d0932030c0c28fdb0c4a037c1c640c389964bbc2bd403d80960c2c273832501863c6c0ac84cb02921a7427f84b50f2a1dcc16182c905a23c7c1c6856f0c4a0c540858f410f02096450b82ed066a084401e418f8096063c24c84a1058a16dc58783571622212c25980a10862152a0c7c04b020a139c35484cb09fe1e5478f87931e36063c1a886250d5e0b7c2e24351862a3f6c973927d00d1063e08586a90b522c548d784b30b462c42082c997020a132c17289a7062a042c26b884b031e4b5c4d082e9887a0a14143918e831f0c2c3ca879f1e3e) (ReplayFast.packedGroup 6 0x444001801509ae0b6c04e84e7087a453c7ed818d022a0d2c02786250c7e18dc0588fcb231e04640b982070a7a01f40e1859700da0c7c36e860d07ea055c2d384270e263c6c38c876f1e3e1e4c3f683fb1f52140c0258bac822b212c26b82db022210f40c681470122463a00ac31505b6005400090408227126409040e589b218dc2ae409d801e212c31e811100060b6c0bf8ddb0aba0bdc13085a11bd60e2200dc5251395003e072800f013a042c18a800305b60a3c00d821512fe27144df8309080a0b9427189c68037039404e800f00060c5408582db051e0c8412a898f13124984936400f81ca042c26e81ad0006003c089801b0a3d044e3508003002a003c0c284e101ca247408581ad09ba027418a84ff0f261e7c78b86f3003606f408982e30b3e271a089c37102be264200ac2db062a09748e9855f1442044c014400f800602740728097002a141408a800f04aa25fa08ac2db0319003e00782c924ba057c1ff8422801f04540af87510ee6003a0afc309225900560018097013a0394263851f131226fc00a8309096e27ca08ad0d50391027604e80e502cd0276072810b062a13740d680030a42273c16d84c7022a274496b87930f0602744dc90d513ae006c0de4115898e025c4dc90d50a0a275a080cb9d0652417c08f83cb17d50396072818502c60c54001810104aa057a00dc315022a172c35e91d708e218d4301840109ee0bd494c81e1088e006c29e415f898e4a0c954929f022a04840af824717d504060b18255000603940c284e702160c5494184ff0f261e5478d87831e3e4114080818b022a06f20c5c00301ca4a0c16d810b062a0a3c0c541bd835a084400c8fc282034a0c16d815f048e02745f540e582c6095407240f797c214945e740e589ce000c072929f012e084c03280370f261e541948f1b1e3e06f407b40e580060b6c222810b020203940e792a881cb1414073850505b6111408581bf178a073c2cb809103d6051c1eb811901c906fe19484e709fe1e4c78b90cf036307a45f14163837e06140d8828d09ce042c001823d09fe1e4c3ca8f1b1e3e4114101832502c607641484203837e08f4001818505120a9a0dfc1b1051a042c18a800305b6080c0b184f5037e0df486391bd01660bf40e14163851a139c0b1828709fe091c3ca82851e3e0c2c1bd8290840706c455d8ac109a6080c3158487002506c618a800304be061411e81b1064a0b0419290c7250a02cc08c811f04220b5411541b183620a9a12fc50502c6097c19282b10583131c15ad0cf15ad0ac628281010562145455942b18a0a058c12f84e709fe1e4c78b8d4925de2b72153cac320be091c553418d888a042c18a83fd09b6054c05380ad09d606320dfc28d25de06fa148cab1226e2aaa147c25d237a0d6a144c4e703620a3427f87951e3e1e4c3c18f1b000606140c582db013a2aea0d8c18502422a9c0d8828882ff0b6c0bf90b88317139c0c541cf835a09b4056818d8112051a0b1c10b047a073c00182db0122051c2698119025a3c340c687190fda35240b1428d8996131c571428795ca2bc4289840484072b0c94f8331259a080c294425f80062b0c55d8247098e4b3211ec499056108ae2cf8ab284332b0c55e81b98662167a080c31705ae1a84080832b0c6a09748ef8333025a01240dc42118be21b6c22986d2812f0ccc04b41ed880a2aea0ecc2d704ba4a14877811901663d2c0e182f3237904d627a837d084217c48bb860f0b2604d20cac4e70425032e56182bf1571025e0ce8096813b09741ad82a70431000e001809d0d420c5c0ca810b035a051484582f705fa032a0e4c2b51321065612e82d70329039621380ea813b000c072809c818301944c3409d813a030400181c90a42139c94f81ec839f1274203418d893a2aaa04ec00301ca0272009c4e7099613fc3ca8f1f25a6004a04ec0c1000606340e481cf013a293a0e7c18d09ce132c27f87951e3e1e4c78d8003039203040c541c982160c5412e82d72351065608091a8831b03040b3c9d50416045e4e784ad1301039642581450726045c12e82f70197455c8478fc2818325a412b80c102ce4bba060c25704aa282a04ac2570129004e55385271571003e211914513c9000e00180130012003c06081cf093a0722060c00f0006004c0048257093a0954506400f801e0b5c09d8141062a000c0098445019625a400480e501820ca40c692a1219e2f6a0c6d0cf17c503060608a3281cb003c16b813b02820c540018013088a032c4b482c305c6095c273809509fe009c3c98309021e2852065c1ad002a006403d8fc3066e4794288824105fa082402685f50a89004e007800309ba05040d6813b05ae0b0c0c280130cee039424c89690196095c237815f972a2e74263850d227503963c583d105ee0bf42a34013830a06b416b801312d212640c282c30196039406081218652047c23484a525090396161818504ae032e0658a33068a2922065c4e1012a0c949428027023e057a009c337239e18f41e8846705fa0984027840f0aaa3f2c1a74003801e04ec16b801301ca1b740c6884b00061264034914f1fb6416412b80ca81cf2e4c15f8b9c8197076483e9027069212342788224809712840258501099235246068357184d012e2cd8d49181a034c067400384d2003c0c6844901ca1b7400981410276)))) (q (q (q (ReplayFast.packedGroup 6 0x496c3268253163600b452740f5800622645af8b671fb22d6c05d84cb0d621abc1bb82fb04f216bc2d586270956496c32b84fd0f76178203ac023000e05a40c280030f263c6c3ca8f1f09c200f48b584db003e05243c186c1253e0e5c322928304264b4c05f80bb085e46145b388f116362fa40aa827f05d617c421c85a509d2046c07a83d907ba0f7c27d85070f761d5c03a8bcb1df20ddc2f0865724b501d61f5838f086a460483c8297035d007e8228b9b0746007a01ec00702d2008c00189ab0746275200fcb5f23d22d3a003c023000e007c3c9803d1582106455c403d80ea061400f87930046001c561898104da00f455c4075803e1e4c0118007055e00d455d80d31569007e011800713022b0c1988f1b230a2ae2003c0232186000c003801f00ea034c11285010a06132c17640758006008c003801f0093012494f80650329017e21780650832140c94f849701a62f2a024c9d50832273200fd0c307d61e4c3ca8f1b1e2e3c7c024805f22d6443403a86c3214202d42b38129003e04f47ed862503c62f8209ecf171e3647cc36181490d3e061423b86eb09962f8200fcf1f003e2d7a094c59d0bc60f843e0405f8f2a3c7c4d590a913a901263ca8f1f16d242a45fb40078046430c024800700be04a413682a3007a2f6c0698bc3044a4b8a01ec331017610bc8c280651da61c5c253864d0de200f2094c185055e3ba4217843317b6034c5e1405f85462fac069805f1799001e024802321861e4c78d8f1722d6001c8868075214202cc2ec81e9162642fc08bc253148d001e00180230092430c3c98f1b22d6172c0288b1d000e045c08680d3229e06b45e68245081212840c7411780462f8c0118beb098e000c02490c30f263c6c8b58b1d000e2da418687950e6a0c748eb8625006e47a41738b9d022e16145284007846206140898b9d027a043408181ad015a029c129812914a20b6400390d0827b06140898b9d063a475c869904d17c6057c016813784a62942024c0232186275c02482a3139e034c02f89c88093008c18e91d70182061413687931e2e35244dc80030496265c199896905b2067408b8049089a0adc1cc807302e64b7a08bc33305b206742268249216d03063c98f171a9226e43cb86ef000626ac31284990ca6460c34b8693132e0b0c167858912de067485b403b85b214da011c2550182008c08b813701a606f40b4803a826f0c9400187930f3e3c6c3798136822f008c060825509b60454069813c822b000c4be87950f3e3c7c37990a9049e01740c640238182043412a811702ae008c06981bd0077017c08a402384aa0304086811702ae1aa418e839901a6475c31981bd060e00ec3a58f1b118a06fc0cc8185066a008a0dfc05f159d06f6001805f153100ee192833905a24b641278003154a041401d8a0302e611420abc00312fa26440cc81851e7a04f64c38983085e4b8a060c25502ae06f409e80c1037b136c00187930f3e3c6c37981bd064a04de4628136837b1e7c37987951e3e000c4be898900ba41dc127818d92fe263c4bd831d04e1055e12a8117018204f6273813d0e963c6c46282a315ad04f627382230006055a060c989098e030208bc2550f261e7c37981171e360c944628255000604de96c8a9c822f1e7c37981168047043479e84e7064a3c6c0ac80b31e1a04644628f17049e140c219818d18022c7c95f8023026e12dc32685d9027a2e7a0c6c0d30489037606e82ae804f0c9c013418b96c6044c5a7417f96d22d6c1ce8b4e82cf2d845b4833108bd058e198832d1639057e2738119025a113c0c2415785462a7a092c7751389045e001811712f9040e09281028243000c4c8897d06a2261c193897b085e019471e879f0bb225a437990bf00ba25fa08ec22f130d045e90c8990822b0704566411182320d0a05fc0bf023a4312072c3250aed027670a82731db900ee896803a812f07ec500408196ce15043c68a9680d31f340ed401b8c5e006a01ec37508ad00ee12a8a94805b0b64858401b858e48c2009cbcd00762e3a007c9d7137210a44e64003800649cc1348003010212640098003007a003c265824b049e2b02009c003007a092c0098269005a000c040846d007a093c02540138026000c939401384d2000c040846d034a000c01e824b0025005605c815a8027003c2638003007a0cb415a400f8006498c01e4009822e2752001c00304aa0022001c00900360614270809d0006004c0078111131e132c18580150932498419e897e8037000c00780130012027404b8255131e49844bf84cb077a3f6a004c013001e044400182db0012260404e806909c2275442580150932132c18889b909fe43543ca89d71e3e0cdc2f886af01ca44a2004c00305b606340078013130200244ea820b00350396312855c80fb2fbc0898b9a80972a9c0898abc80270274007811100060054025818500264b5c26584c91dd212640908bad01a610cc5d2401380260c940258185001e04440018015062a0b6c04e84e70f261e5478d8f1f208a0564059853d01ca070c33b8f9b00fa0bdc7a08625071a095455840138096061400781110006005404e8013022a12942658b9b034a11a208ad2d70309004e0258185001e0444001801510960b6c04e87931e363c5c8228b9b09324b6c0098b9d0c4a0cdc2f8855d2251012e007884b0142) (ReplayFast.packedGroup 6 0x83a060d1e9118a2e7205fc4d71f6902a627590a70051027678f856e81030c8c00f404b8636173436d8265009501f627081cc80bf12e496c4057874a35ea025c6db068101261928162807b041457d403b841a001200dc4d703dd004e270844e801f1a94141400b858e096c13b91e88013193485e4007800e085c6e0400782fa3962002c003000e01240028ab713022a5c26484e7001210c428087950ede3c7c8548ac1001604340d680a1229e0d2c3c48ab880170024002804900062a5c4c084e7000e2adc21884c90a021e5478f90a915820864170804a80130124002898109ce001c55b84c900062a5c55d84d3001210c4054841315122b0428280ca8013012400284d3157626042738149000e2adc2648003152e2af421c811d154e002456084dd063a02a410c82711511002631784c90d3a42a41f68412800b012400284d70012002c273800f0992028c21880a90a021e4c3ca8f1b1e2e1dbc24c84a1030a10f48a7834b0f120fe41ec816116262f0c129801a801f002c2738009000a0434024800700062d7424c84a1030a2f047ed914f06c60d94007927b17ae42a43ef853324f1003e0d6863309823f2c0588bd901322f3c12580bb16223b4c0b986550ae6090a005c009000a043426b8049000e272c0518431093212840ea81851392275421e914f08b206b41a580b1013605844e6800b0079002600284d70092001c00180090992028c21885030f261e5478d8f170ede003c27380a9007610f48a7834b1f421e241fc83d902c203dc0098b1300ae045a01dc0090992003c05484310a061e543b787931e2e028c0ea8005089201240038003030a044c96d805f17c210c428187990e021e543b787930ef2028c26480bb017e42443c4803b01c616c4129803280bf028c02f82e10db6424c2d3856480bf01445ce8b1d026e015e08681ad05b206740e98fe903e100ee05d841a801f002421880a303aa00140868049000e000c4d589d5035a003c0c28fdb229e13043128639009e0dbc4eb84cd12d202444dc82d921f9003e02480050012000c4d580a3086207544ea85030f2e1bbc00782e10db626e485d82c70cb246fa007c049000a002400189ab014610c40ea89d5063a0144281810d09ae275c06085a3013a06ba004c0050092001c00189cb027a00240c284c117b20cc48678bce8013044c5c882e117b214cc11d40058092001c954800525061484273857b093a02a429282c508fa141407240058092001c954800300ae00143228397014610c40ea850313aa2fa43ca80a91e3e46ec58d8253069a293c5e580912302368406a83e6800b015c0018049000e4aa4004805108da082c00280a309fe1e543b787931e2e3c6c00780a902aa094c00d80c31639006e009918101f5004e07391e90361003e4b480910b2e49cc01d8505001d001627f87950ede1e4c78d80a3000a273c054825302aa2c545248beb21aa0dfc5ca40058862028c3bf876f00be02a40aa807d0c5e006c8dd8353069a233c0098bcd052a47cc88680b5016e001203ec0a902fe2da4082816704a60cc480280b3144e176485f405f93562724317834d2375006e317843b01e6425a004c0570092001c9548003030a040427f87950efe3c7c3c6801b001202045f480a900fa045458d8bcb2302094c527401b8092001c954810109fe1e543b787931e2e061402b800309ba0c74090801b25b6028c054805f02ab0c7436d90932176169c86990db06822c4a02fc05f163a460409b401b820213fc3cb86ef030a26ac4e7801b137205541388a1882ab273c00d89b90c5e11844eb89970ca6460434b82cf12dd04860f5831d09ba4aa408084ff0f2a1dfc3c98f171e3606140aa904525b6057c0ab8b9517d602a4090415f971e2f340548271161d055e08a834d16d21b6c75f41559356272408a89ce80af001c02489cb000604f40aa92a924c62c44282805682ab139c5e882a30f263c5c954926316220c7426e81850ae24b6c5c8827117b104f693d89cb16ba2f5c273841c824309c458a411d8c5e0b1c1a341158c5e48f2080c4e10a5503d60a081ac81cb09f45f5405f82022fc202bcbd9057e2f3a024c0f50092139c264805f01ca015a02fc4c90092095402f40f580920c9412a800700062a6c96c874b1e364614568405f80064bbc54e404984aa001c001898512fa01244c790a90fbe1dcc08e404984aa001c4c284310992137402f818500920b24250810d087a260c0d6845901623f2c04d816102410126001897d059a0c1c01380490a05017e001897d1dd20664024c115132100f611780d713d9009e2728026803f138400f4035849e2cb2016d0cf1825008e21789da803f12641d040078006008c003801f13022a5c273802d15820c3c01a818500ea07b201ac01f004600b4560800307462a5a016c169000d007e00380230006007c0b4802d00ea0122016c00702d2007c0118185005a034c01a805f178500b60c282af02d24a7c0328bda803f001c01180030f261e5478d8f1f02d2007c016803d00eb13d40b486a31fb6453c7c2836905520f94251403d89ce45ac001929f072e084c96991e916360a045cd402d93562754186907709961abc8bf89ce803f06143c98f1b007a000c01180070f2a3c7c0b484e122d61e0c3bc86c1003e01d406981a501ea0e8c5f08bcb0176057c1bb82790956)) (q (ReplayFast.packedGroup 6 0x9e00080270076000491480050066010412a898c8083000436d91330c9a491c12a8aae804f000401391e28047000400283190402008c62489fd0a76173410e84c503263cdc0bd80a5006e2ef201dcbbb032627ea019c0011732064c4e940238002008c4fd8bf3064a0c1c16690e11869009e18e84dd04e20012011c04b000b0004002802301fa00f2011c005049e000407e8b64803f000407e40158c32050a009c001002900160008013000a005612789a2800b000400280132356000418782cd049e0ce459a8f1d0e95004e0008b19233a00040028b1913a6004c5f381d117aa45d426891428027000458c89d309da05248ee8001092a133c21c862d0efe3c7c17f8f2d08aa12ec07883ef235e2f52006c0010eea41dc2688c18800b00040068005169200040cc8b4b07e22a42006c24f000b000400289d3002a2c62002c00117e6000e0008b19233a00041f88bf48003003400280130066059400083270196000c93f859e80070014001801f0992147c95989ac803f0004193859f0195000e00f8001800a032c01d800101023dfc01389d48003003400280cb0046000c10083191356042c16b9041000214d2011c03b0045000e00189cb259e3e3406b402381962754011807c807700140068299001a001402084dd0632087425f84c51396156c0528431006e00ea020c4c9139500ee06584e1000614043c98f17259d00ce009800d000a032c001803313ca02047bf829913e626dc06e89fe8067004c06584e1001a00141008003099210c428087951e3e275c01989ff0ade169c01d89b7083e02aa01dc07d019500ce0018013001a001406584c909c210c428089d70f3e1bcc18c84dd043a12fc262855b014a095c01b8979138e14fc02e89b68027003400281650196001400984c9098e132c019905f00762ea45d68b91256606645a9403b8076004c0198005001a489404a403b801a00140098319019a4aa405f84d5014a00da019c0130992001418c80cb001a000c2a18517017e1354052803302262eba019c005063200da009c0130372032a009c00d000a08040658003006600ec02080130092047c07584310302095c5bd81ab14d501260018bbf16b20c2c06f86b10b4e095c20f8a40802700cc00980ca80834bbc00180cf24d2095c059845d14e100ee01992ef0196044c006800506321314052821d09ba12fc2ad803700062ed2009c325002500de10083330a1605cc01ac2010666142c7a281a9034e05d41104033806605240658003006e10bc05d806505d64a5c3c9803507b62f6201ac77909c21cc423a84568067000c5f1401f800a0664259400d800a003400f8003134e04142598199132d009e4d580dd139d007e013832f001a0014259801f000a00cc0408035049e275201ac4b3065e4acc01a846b135900d621284c90332272a019c0050966020c2728033235e3dfc07889e700d226ba019c005065e12cc28f859e804f0034001824f13ad007e265859e801b003400f80cb000a00340e8829d0e321fb496d85390006093c5ec401f820a000c00280810966012400f81990006012400f8b11086208ea00fc10500062cbc58e84c900270c1c00f400d801a00cc01385b5057e00ec00284b3002605e45894033853a3c6c3c98003000a12cc157824f03ad009e0018027020a2d345a080dd0195009e14e8f1b0f26000c00284b3055e093c5f54013820a0cc434f84e7029200cc21c849301ba415487792850a52401458d859d0236197c32d8026801b004c2e583cd0c4a00140018049096600348d780f101ce00d400a810503322c5201ac0031876433c6174013806a0614001804900260054932859e802700d427380030a2e30ec27f879f0de6498c009403386621a7c2738149098e124c21c82bf0a5243bc80290550cbe02d40944027816a02dc06b879509920afc198869f02920c1c013807f01a2035481687bb09f613f40ff835502e21b9c135804080270414001805f1639000e04e800306261a8c00983370be214bc43682011e8a16f489481c5043e160c13d91c506f9004e0098105049e02740018f7f01ca132c0098105013a000c259849925ae1e4c3ca87990ef21dbc3809263139610c497289cf1096028405e89cd05720934071841b01861e241bc85ad006503960098105013a000c25983f101c9027607d80f3000a17c483880b307e212cc270801302ca0c640168f3b017e169c60d849909fe431c3ca809d136903ee07980050be241c4059820120260fc425984e1001a004c06689ab16ce062c24c92d721de1e5416f8f1f080a1ac45b085a7020603de18c81771e7503ce0098105000a0fc41278005002603344d5832d006e2d7a072c0cd01c9039e26382af0872124c13740238862008a034c4c700d20a8a009c00507e2004a040c1d1000900d600680048027001400681850746004a016c201066e17c48944013800a004c0068185093200d404084c902ca49fc192802c810300340c2830725ae007c3ca832506423c7c09282570a1225da01ac0810992039c0e8803481cf131c1278b3e81030c1c00f8081064a2692009c00d030a033496b87950efe1e4c3bc89d501ce2f5c5f0814909c202ec01b801307b60ae417584750dd5039e8d781d101e2076c5f440e58932498c4ea40cda4f6074494f407d899601f2065c4b30009030e26490db019a) (ReplayFast.packedGroup 6 0xa48648207013e0c0c038c23712d202540254057879e0e140a381ad025a3cd40988240808f00040018005030a015c0218139027e06b403892290076011c04480ad1f96000401d9229240a009a038c07700ae04fc0d68003000a061403880531c863f6c31c86330f3a024a04bc001157e49145b240938c1e05cc01340718db601dc02b8043000601440028185229e01c2043ce51091901c60138087012625a40258071012b01341e2805e810f000401381f3032206740418b6517ce274c5e48bf5173218bc005c49f247613cc0054083800209545508aaf06d62bba024c00116ca2f9c5e48bd5009218bc24f834d24163af2024c00100922f22040c02101620264133407d93fa030461b407780ae1b6c048803b00c901a6000816e80cb00040028185000628044b4804b249e0134874874b00be08e4087405f8002454202bc0010006014418e84dd000a061402b810d087a02fc8a78147009e046409684eb2452026c0b0929909be07ec02cc969009601341a140578006014402b81fb0075015e18e84dd000a061402b81eb00a609b40a3814b0b9610d48eb9163082a146c145405780b2000c028831d09ba07ec01c80570b460eac1d28e93075e39f202bc0010006016402881fb007203bc002818521a61ad404b805d028e052c02f83a500ae001c508405f8c060a4c2a8405d82563dda02cc00300a200140c283d707a60e141c186db0c0607ec04b8059025a04cc81481ad1e6a090202cc001000601440fd8005030a051c08480ff0052081c4b4838b0096493c02690e90e963c6c0ac80b30482090c199807a809b0004921404b8002470a024c00117ce2fd45cc858717a9010674880e11b0100f65c28d7f01c23a3201dc001067e2d941678a4c807300045e48acb04a2296a01bc60504360f34869859880672f24016c2551595009e00085c68047127c53a40178002077c0e38a5a8007000400281850006005c01186dd02ca00b4914802700663f6c5c28257005f3a9477e81410276051470d8e2b1b5a035406d802f1c16377c7e1807900ee3b540768e7880670c643229149017e453c14d80a5055215648a3922d015100b60008003002e008c36e8201063200140c283330a160104016833f00663f6c5c28ea51aaa095c01c8a81147a25d2019c6430b923cda016c0010006005c100833302ca008c5b28bf317aa274c5fa84d109f1009e0008b6517e62f544e98b9917ea134474f402380060c64002818503f213d414085f106fa492c83840178002000c14c8005030a060c1008319002e008c29d85cd043a13143128f3702da01342ad80a5006e48a4016810d0952453c14d81730b2e0244307814720fe077478384df004d00b631284dd018a191c1f4861b0c3202a426f819f004f000401389fd136612bc4e140278002009c5bf8b8d24062d5a013c001060e088c1e2803a8047012c00140178002000c14c820106322f544e98bdf07b610ac05d83f10a762fd42e683311cbe3cdc2ec922123262e62009c61b01510026000800500120612005c6551c11000e001800b03a200040088013007a268c5a480170445004e127801180022c645b28bf313a62f9c5ef832d20ee1c448c2400b8006002c01180130716004478d874b049e088c01e402380022c645b28bf317aa274c5fa830f0c5a13447fc9194801700040018005030a002c004d1ab0002008c914824f0011008e000839b049e00f45a48b3d059a49b2005c00116322d945f98bd513a62f7c268832d22864612004c001007a2cac5848b4909a20572001c001000a06140c1800322de02bc8d78f3905a603c40848625019201641f88023001226cc4d189fd13d60c1c16684ef08810026004800a8047000458c82cb13a5002e000824f007a2cd458483070015000e00183f1004e008c1278001007a2d2c2c08b08804f000458c89d322422e62001c001000a06140c1800307e21734011802700120b643dc4027863204bc0d682d3010d008e00089a313c227f424889ea80130e2c0088f1b0e960022008c001118a45ac59a40098002095c111803d171a28c405c80091da5000e0008b1913a60b2c3608002800b000407e8005002200045ab89b3023e13b432c8b6524520a82008c001000a2d94000800522f2000400289b300222dfc5c680bb02b5005e000874b0e9a3c6c78f88c5185500160198023000a005c0b28048802f008c31680010066009c914801704aa0004557898d0cb2491a00bc001004e48a40198023061e001423691a5005a005c8ea8338805b0c64187857d04b200b410f8f3b02da169c13a87371f55009e002802702ca00cc011804984aa00044c682cd08e61d2c78d88c515b5009e011862d0066008c002804904aa00041878ad509a21abc3ea8f1721122bbc013825714210126000803300460c3c008924f059a41ac268819918490106910819d05b211940b940338002008c187862d00662fd40208bd513a6102c2678be701a62f2424d842d06ee2f7a020c00109a216344e94033806600040028011157e009c8d840358b66028c6ec40278be20cdc0ce82d9087e4a3411f866d040e14c40b54011800a17c418c82010afa142401a802d04c6404c07b80111f0e087a011c0230332000401389d2802b137485d909321a6041c00a40278002194c53f40238002008c013896117e900ee3a58f1b01f1))) (q (q (ReplayFast.packedGroup 6 0xe1c039853d05b9002e00780f50276000c00281850016086c302860b079a434c32384430c2e122c246801500a63ddc23d8018802b165c009c0250095002e000800f01ea0c7426e81450006002c1e685a31d0e00541eb803280171b6c007800300a2051416186250026007416c800b03ea0644041400b80022f9c4e98bc917ea002c5cc401d803a00960008f28803b00045f38bc9078e2932009c51b21a61b6c00780f5063a137433d8145000a0614009920b054a0acc04c83d307ae40d421a83e88027003c07a831d09ba00140c29147003a07ac012804f014e004a00ec005030a451c00780f51f861b6c001814507ae180c21a8027003a0904011c191010600860008f24803b000c00782c30db6009c07a80210c063f0c002831d0cf60a5416c8333070e43740fe80290056012c0268001249e0ce43a58f1b0e9a25a402f81490d3e44348f9807f0e82018407481230e1a02d427d401587560e9400a83ad07523ada00ac3b52569003e0008003000a06140078015027204fc00e8039245200ec048803d1fb6453c1548022807b00043228b851c363bf471586911e06031c0f38e61036e39e201cc01d002a04e40078005030a00e47ed914f0ab20aa4321848d0a4601aa01cc0010079007600080150272003c00281850dba0074914803b0cde0244011c3f30919007600786dd002a00140c2801d0046135c21e804500ea0a6a011c001001e1b7400a8003000a06143228b850046031c30285ff073e08d455f8aed15c246949364023800200540078645170a3a5409f8e0f003a00140c286dd09ea000c74c80430d9219ac3378ea10ac200e48a090571cc638d40dd802314b500e6000864d1d3206cc0468f9d1d023e8483281f3073e06445508abf053e2aba00ec005030a003c36e84f5002a04fc09c80030122022c0478187003a00de00d8ffa803b000436e84f50d8219145c28e351402387c034809704520a042f8837d154601ec750864d21d2398c3a5874f0ad6019c78d86ef118a143c3e1872f032e06ec34a40158002003c0028185002a48a40968147029604343228b85036a00040028185002a48a40968147021a052c0a6800f00761b7486882350cde004400486030bf6007200ac001001e00140c28015006e00540078005030a00e401f8d810c8a15348a7804101b61e746e5403f800200140c28003001e005401c8597077e00fc71c8069012e2a8c01b8645021a051c1c58110807f000c00281850842280201cc03f0c8a453c1548e9700723a6a01fc001006d00f6322852c80731a1475340379fb614b200ac001001e00140c2867b0dba00dc00a860b0bfe00e47ed803c807313d43228395021a453c22d86d905de018a00ac037000a061400786dd09ea000c00a80390c8a135c21e803f00870df401340398002051c0968fdb170a3a546bf8e991c1e0edc5e48b6f180e302c5d1844b078100560008014806f003c36e8003000a061401b812d00721814305858f026a009a01cc001000a000c00786dd006e04cc0c284f50072010c7ed8b851d2a35fc74c8a011c1e08a41be8c3d1bda398a021c005030a049c099812d0256003c36e84f50cf61914842914f00360d9422d80a9044e0df4064809b07720d6201cc001025a04ac01c8645170a0cec74c8e9507a612143428ea2807313d48a7801b1f42089c1be81f707063daa01bc001028e00560a5810d0c8a2e146e480db1afd003e0008005030a00dc85d90930aa6003c914803b025a08c400a81470086024414d8056802b000401b9093001e16e40028185245204b401d90bb0aa60c7426e814b021a434c323806f0c36068486482bd0576068c17c80c90aad003e01b90bb2126154c0028185001e04e409f81ad002a015c721914e802f000403e4015800a061401b800f027e06b4023809100c9003e01b9093001e005c0998015217600140c29093035a390c8a790d3002e000c0288005030a07ec01c805d0335005e84985b9046242ec2a9800300a20c7426e8005030a051c086875321a601bc2468f6f086e3fdc0fb8016801f00dc849800f002b181c020400f800a06140078133035a0464001805109ba1a840fd8015087a1164275809b0986137c02c4015800a061401b800f026606b411881eb07a6120c00a404789ea130400a400f806e424c2dc82312176154c0018051063a13740028185028e04240a5810d1ebe434c32383d707a601bc30d85fd070a432405481fb045a009c103800f00e2027a01bc001000a0614023821b006e48a401d812d0b2e17fc30586050b220f34024805700e6010c0f38077053501260028185025a051c0a590d106b900de023821b000a061436d86050bfe0f3401b8043027201246d78057229e0a6c80c848d0aea482c159900b00ef0adc1f14057a1a6191c30b80868093163c1e183c9091a453c90586690c8d00de0238605079a086c18e8005030a015c01b80530ea602fc0a3804f04da0dba01bc057008e18141e685ff0db6086c0018051000a06148a790d30c8e00dc30b81f10322009c21f819f091e09b4041804880af011c30283cd0bfe182c0018005030a165c2c7802700ae0eec03b812b025a04cc098857f035901de0a3848d021a146c1594057800a061400186db008e182c2ff80270b2e18141e6821b063a1a848a783cf0c8e0e1430b861b00ae04240a580ff0266) (ReplayFast.packedGroup 5 0x240018007001e04ec0a08005030a19148a783630036034c321848d0a3a0ee4309400b9e0636b477e83b700190026003800f028a04ec0018005030a014407a90bb212600248a786331c86002c8b181428017449c0a1848d0026160c0fa400989ba001c85d90d3063a146c0378005030a003c09d90930aa6191c22190c902c2000c028814500260b6401181f4800f003c09d8141000600140c2800b0dba13d401b80070bfe08d416e81e50b2a009c27a833706fa08fc10482aa800f0004004800b0dba003c0a2813b02820b0c0018005030a19145c28015000e003400880171b4a0ec46cd4017876e0ecc77140119b423bc41da8edc801b0004019400780022e1432286dd0c12180c0088fa10052003426d8153060a001c8d283390e963c6c00b802b0059001e0008abf17ce2f2424f8006801b00045c2864500422a8c8d283390e9a3c7c12a8aa1001a2bb2016cdd71abe0edc6ea402988120db2008c4f5002210dc26d841714ce054c864848905de0bcc3358f7700f2090c013402180022afc5f9803517a900460a884370802004400b802101dd00460008bc9002211fc077402188fe009a00bc0010059002600586dd001e00140c280090bfe165c11a82dc801300040058005030a003c0a0813b0dba13d401b8b850c8a19ec0a28003002a0084014916307aa0e14018800909b60d841af815305e20bcc05485bb07ca01b42218f4e801300040188005030a000c007813b028a19ec00586dd028213d401b8645170a005416e8017004200a4004917706b215549248372806300040028185001e0514001813b0cf6002c36e814109ea00dc3228b85002a0b7400b802100520f541c281511d0e45dc0048403247e02b2014cfa1071e13d430483b9086a123436580290062036c6d48da11b4a35bc1198d928063357c6dd8dd91b86016c0184029829e013c04040218002002c0028185001e050409d86dd09ea00dc00181450c8a2e1400a80170586469455183390e963c6c16e81b307ae0f4c301843500120084014802b84aa03447ba898c805337346eb8db71bba37542b08f9c80430cdc0a8912908fe02642a4401780022d945f389d317e62e648fc9076802b00140c28281004d002e33d800f0276000c002818500a203d436d800b1fb610f48a786390d6a013c00a829b0f3a103426f80170bfe00842c8807305ea009a010d0271b7a123200bc001001e0b0c00180290042013492783390e963c6c00b919b22f500a600781450006007616c802500022f245268097010a162c6b54015801e03d400281850016453c0278fdb0d6a18cc31c831d0cf6000c069802701623f2c0b9809900aa)) (q (ReplayFast.packedGroup 3 0x3400982d90049005600281850006003c0a0813b028a001c004800b002219147ae8395229e148c246829301b241f4240401180020e3c2c9859703120b7414a80111fb62e1470d8e2b1b5a39840e586fa802319141ca914f07761232006c00107022f9a005c003001e0514003800901ea424c118860700323f0c06c40098002001c00781450006002400680110c8a2e140054011801a0024001800f028a04ec002818509ae10f48a783911f4212347b7801d040900360008009001a001c00281851fb62e1477e800f028a36b478181411c36000c1618027045230f473c801100270b740d9802e80230ab43428f0a801b) (ReplayFast.packedGroup 1 0x1f0002000c0028185001e0b0c0a0813b028a001c004800b002200547ed8b851dfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29710 : (runProg 6 (evenMask 217) (s29710,get4 s29710 0) p29710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h78 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4206 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z5313,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R Z5766 u103 103),Z1954,Z1954⟩,⟨(R u120 Z2872 120),(R Z7151 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z139,Z4386,Z139,Z139⟩,⟨Z1347,(R Z5411 u112 112),Z1347,Z1347⟩,⟨Z2232,Z6096,Z2232,Z2232⟩,⟨(R u60 Z3055 60),Z7694,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4559 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),Z5522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6543 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,Z7835,Z3395,Z3395⟩⟩,⟨⟨Z926,(R (R Z5211 u79 79) u96 96),Z926,Z926⟩,⟨Z1789,(R Z5630 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z6838 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4232 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R Z5335 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1999,Z5805,Z1999,Z1999⟩,⟨(R u113 Z2939 113),(R Z7363 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z247,(R Z4439 u103 103),Z247,Z247⟩,⟨Z1383,(R Z5438 u112 112),Z1383,Z1383⟩,⟨(R u60 Z2259 60),Z6196,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7727,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4603 u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),Z5544,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z6604 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩,⟨⟨Z969,(R Z5229 u79 79),Z969,Z969⟩,⟨Z1827,Z5666,Z1827,Z1827⟩,⟨(R u113 Z2713 113),(R Z6866 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3765⟩⟩,⟨⟨⟨Z61,Z4274,Z61,Z61⟩,⟨(R Z1197 u88 88),Z5362,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5852,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),Z7525,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z320,Z4491,Z320,Z320⟩,⟨Z1412,(R Z5462 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z6268 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R Z7758 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4651,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R u24 Z996 24),(R Z5252 u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1851,(R Z5708 u96 96),Z1851,Z1851⟩,⟨Z2769,(R Z6952 u108 108),Z2769,Z2769⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4330,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R Z5382 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),Z6012,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z7565 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4527 u96 96),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1469 29),(R Z5489 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R (R Z7802 u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R Z5601 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R Z6730 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3641⟩,⟨⟨Z1019,(R (R Z5280 u79 79) u112 112),Z1019,Z1019⟩,⟨Z1894,(R (R Z5730 u96 96) u103 103),Z1894,Z1894⟩,⟨(R Z2809 u56 56),Z7039,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4211 u79 79) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),Z5317,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5772,Z1963,Z1963⟩,⟨(R u120 Z2880 120),Z7165,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4403 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1354,(R Z5420 u96 96),Z1354,Z1354⟩,⟨(R Z2237 u108 108),Z6128,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3062 60),(R Z7705 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4566,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1502 29),(R Z5527 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),Z6556,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3418,(R Z7848 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z931,(R Z5215 u79 79),Z931,Z931⟩,⟨(R Z1814 u103 103),Z5641,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4246 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5342,Z1148,Z1148⟩,⟨Z2032,(R Z5817 u103 103),Z2032,Z2032⟩,⟨Z2952,Z7390,Z2952,Z2952⟩⟩,⟨⟨Z283,(R Z4451 u112 112),Z283,Z283⟩,⟨Z1393,(R Z5446 u103 103),Z1393,Z1393⟩,⟨(R u45 Z2303 45),(R Z6208 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z7733,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z546 76),Z4619,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5553,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨Z980,(R Z5235 u79 79),Z980,Z980⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨Z2742,Z6875,Z2742,Z2742⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),(R Z5366 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,(R Z5868 u112 112),Z2136,Z2136⟩,⟨Z2997,(R Z7539 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4508,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u60 Z1420 60),Z5467,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),Z6284,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,(R Z7776 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4668,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5579 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩,⟨⟨(R u24 Z1000 24),(R (R Z5258 u79 79) u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,(R (R Z5712 u96 96) u112 112),Z1860,Z1860⟩,⟨(R u120 Z2773 120),Z6989,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4350 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨Z2187,(R Z6028 u64 64),Z2187,Z2187⟩,⟨Z3041,(R Z7598 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z420 1),(R Z4531 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1475 29),Z5497,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),Z6500,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3326,Z7810,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5193 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5607 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6798,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3647⟩,⟨⟨Z1029,(R (R Z5286 u79 79) u103 103),Z1029,Z1029⟩,⟨(R Z1920 u103 103),(R Z5736 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2815 120),Z7085,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4218 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1099 24),(R Z5322 u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1971,(R Z5790 u103 103),Z1971,Z1971⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7250 u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4419,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1358,(R Z5426 u112 112),Z1358,Z1358⟩,⟨Z2241,(R Z6144 u108 108),Z2241,Z2241⟩,⟨(R u60 Z3072 60),(R Z7711 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4586,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),(R Z5533 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6572,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩,⟨⟨Z936,(R Z5221 u79 79),Z936,Z936⟩,⟨Z1819,(R Z5654 u96 96),Z1819,Z1819⟩,⟨(R u120 Z2661 120),Z6850,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4251 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z5347 u112 112),Z1167,Z1167⟩,⟨(R u8 Z2045 8),(R (R Z5823 u103 103) u112 112),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2965,Z7513,Z2965,Z2965⟩⟩,⟨⟨(R Z296 u72 72),Z4464,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1401,Z5452,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R Z7741 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4627 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1569 29),(R Z5559 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),(R Z6636 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩,⟨⟨Z988,(R Z5241 u79 79),Z988,Z988⟩,⟨Z1835,(R Z5681 u103 103),Z1835,Z1835⟩,⟨Z2753,Z6893,Z2753,Z2753⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1212 24),(R Z5372 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2152,Z5968,Z2152,Z2152⟩,⟨(R u60 Z3002 60),Z7543,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4515 u96 96),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u60 Z1431 60),(R Z5473 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),Z6408,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R (R Z7781 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4687,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨(R u113 Z2552 113),(R Z6700 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩,⟨⟨Z1004,(R (R Z5262 u79 79) u96 96),Z1004,Z1004⟩,⟨Z1867,(R Z5718 u96 96),Z1867,Z1867⟩,⟨Z2777,(R Z7015 u64 64),Z2777,Z2777⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,(R Z5396 u103 103),Z1323,Z1323⟩,⟨Z2198,Z6064,Z2198,Z2198⟩,⟨Z3045,(R Z7614 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z459,(R Z4545 u96 96),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5508,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6516,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,(R Z7820 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z903,(R Z5201 u79 79),Z903,Z903⟩,⟨Z1762,(R Z5617 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R Z6805 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩,⟨⟨(R Z1036 u88 88),(R Z5296 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,(R Z5742 u96 96),Z1936,Z1936⟩,⟨(R u120 Z2822 120),Z7089,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4224 u79 79) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z5329 u96 96),Z1114,Z1114⟩,⟨Z1983,(R Z5797 u112 112),Z1983,Z1983⟩,⟨(R u113 Z2927 113),Z7285,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4425 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R u60 Z2248 60),Z6164,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7720,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4592 u103 103),Z512,Z512⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5537 u96 96) u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z960,(R Z5225 u79 79),Z960,Z960⟩,⟨Z1823,(R (R Z5658 u96 96) u112 112),Z1823,Z1823⟩,⟨(R Z2678 u124 124),Z6857,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R Z5355 u103 103),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5841,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R Z7521 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u8 Z308 8),Z4476,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1408,(R (R Z5456 u96 96) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6252,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,(R Z7749 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4643 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5565 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨Z992,(R (R Z5247 u79 79) u96 96),Z992,Z992⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨(R u120 Z2762 120),Z6918,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z5376,Z1254,Z1254⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨(R u60 Z3009 60),(R Z7547 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4522 u96 96) u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u76 Z1447 76),(R Z5482 u103 103),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2363 109),(R Z6424 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7798 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4703 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1735,Z5597,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R u24 Z1008 24),(R (R Z5269 u79 79) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1871,(R Z5724 u96 96),Z1871,Z1871⟩,⟨Z2787,Z7028,Z2787,Z2787⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4378 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,Z5402,Z1335,Z1335⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7631 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4550 u96 96),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1490 93),Z5514,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,(R Z6532 u64 64),Z2446,Z2446⟩,⟨Z3352,(R Z7827 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z920,(R Z5207 u79 79),Z920,Z920⟩,⟨Z1783,Z5623,Z1783,Z1783⟩,⟨(R u113 Z2605 113),Z6831,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩,⟨⟨(R Z1040 u88 88),(R Z5302 u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1946,(R Z5753 u103 103),Z1946,Z1946⟩,⟨(R u120 Z2867 120),(R Z7121 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4197 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4207 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z5314,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R Z5767 u103 103),Z1957,Z1957⟩,⟨(R u120 Z2874 120),(R Z7152 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z141,(R Z4391 u103 103),Z141,Z141⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨(R u60 Z3056 60),Z7695,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4560 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5523,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6544 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3412,(R Z7841 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z927,(R Z5212 u79 79),Z927,Z927⟩,⟨Z1799,(R Z5631 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6839,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4234 u79 79) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z5338,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z5806,Z2001,Z2001⟩,⟨Z2942,(R Z7370 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z263 8),(R Z4440 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7730,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4615,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5549,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6608,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z970,(R (R Z5230 u79 79) u112 112),Z970,Z970⟩,⟨Z1828,(R Z5667 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4276,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),(R Z5363 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5855 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),Z7531,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4492,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1413,(R Z5463 u96 96),Z1413,Z1413⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6272,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3234 u64 64),Z7761,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4655 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5572 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6672 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨Z997,(R (R Z5253 u79 79) u112 112),Z997,Z997⟩,⟨Z1854,(R (R Z5709 u96 96) u103 103),Z1854,Z1854⟩,⟨Z2770,Z6956,Z2770,Z2770⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4340 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5383,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),Z6016,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3025,Z7585,Z3025,Z3025⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4528 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1471 29),Z5492,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),Z6444,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,Z7805,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4730,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R Z5602 u96 96),Z1752,Z1752⟩,⟨(R u49 Z2578 49),Z6740,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩,⟨⟨Z1023,(R Z5283 u79 79),Z1023,Z1023⟩,⟨(R u109 Z1905 109),(R (R Z5731 u96 96) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u56 56),Z7054,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4212 u79 79) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1088 93),(R Z5319 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,(R Z5781 u112 112),Z1966,Z1966⟩,⟨(R u120 Z2883 120),(R Z7171 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4414,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1355,(R Z5423 u103 103),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3066 60),Z7706,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4567,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1504 29),Z5530,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),Z6560,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R Z7852 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z932,(R Z5216 u79 79),Z932,Z932⟩,⟨Z1815,(R Z5645 u112 112),Z1815,Z1815⟩,⟨(R u60 Z2648 60),(R Z6847 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4247 u79 79),Z35,Z35⟩,⟨(R u24 Z1154 24),Z5343,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2034 8),(R (R Z5818 u103 103) u112 112),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u60 Z2958 60),(R Z7396 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4452 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6212,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3179 u64 64),(R Z7734 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4620,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),(R Z5554 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩,⟨⟨Z984,(R (R Z5236 u79 79) u96 96),Z984,Z984⟩,⟨Z1832,Z5674,Z1832,Z1832⟩,⟨Z2743,Z6876,Z2743,Z2743⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4294 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5367 u96 96),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2149,Z5956,Z2149,Z2149⟩,⟨(R Z2998 u124 124),Z7540,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4511,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u60 Z1422 60),(R Z5468 u112 112),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3244,(R Z7777 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4672,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1712,(R Z5580 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z6688 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3614⟩,⟨⟨(R u24 Z1001 24),(R (R Z5259 u79 79) u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1863,(R Z5715 u96 96),Z1863,Z1863⟩,⟨(R u120 Z2774 120),(R Z6991 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4351 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1310,Z5389,Z1310,Z1310⟩,⟨(R Z2188 u108 108),Z6036,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3042,(R Z7605 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4534 u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),Z5498,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z6504,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3330,(R Z7814 u64 64),Z3330,Z3330⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5194 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3649⟩,⟨⟨Z1030,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1030,Z1030⟩,⟨Z1924,(R Z5737 u96 96),Z1924,Z1924⟩,⟨(R u120 Z2817 120),Z7086,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4219 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),Z5325,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1972,(R Z5794 u103 103),Z1972,Z1972⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7258 u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4422,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1359,Z5430,Z1359,Z1359⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7712 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z4587,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1531 93),(R (R Z5534 u96 96) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2500 49),(R Z6576 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3462⟩,⟨⟨Z957,(R Z5222 u79 79),Z957,Z957⟩,⟨Z1820,(R (R Z5655 u96 96) u103 103),Z1820,Z1820⟩,⟨(R u120 Z2666 120),Z6853,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4252 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,(R Z5352 u96 96),Z1186,Z1186⟩,⟨(R u8 Z2048 8),(R Z5827 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2978,Z7514,Z2978,Z2978⟩⟩,⟨⟨Z300,Z4467,Z300,Z300⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7742,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4628 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5560 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z6640 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩,⟨⟨Z989,(R (R Z5242 u79 79) u112 112),Z989,Z989⟩,⟨Z1836,(R Z5685 u103 103),Z1836,Z1836⟩,⟨Z2754,(R Z6894 u108 108),Z2754,Z2754⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4311,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5373,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨(R u60 Z3005 60),Z7544,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4516 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1434 u12 12),Z5475,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z7789,Z3259,Z3259⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4688,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1730,Z5589,Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z6704,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩,⟨⟨Z1005,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1005,Z1005⟩,⟨(R Z1868 u108 108),(R Z5719 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2778,(R Z7017 u108 108),Z2778,Z2778⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4366,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z5397,Z1327,Z1327⟩,⟨Z2199,Z6068,Z2199,Z2199⟩,⟨(R Z3046 u124 124),(R (R Z7617 u64 64) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z469,(R Z4546 u96 96),Z469,Z469⟩,⟨(R u93 Z1486 93),(R Z5510 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6520,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R (R Z7822 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z904,(R Z5202 u79 79),Z904,Z904⟩,⟨Z1763,Z5618,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z6817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩,⟨⟨(R Z1037 u88 88),(R Z5297 u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,(R (R Z5745 u96 96) u112 112),Z1937,Z1937⟩,⟨Z2828,Z7091,Z2828,Z2828⟩,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4227 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5330,Z1127,Z1127⟩,⟨Z1984,Z5800,Z1984,Z1984⟩,⟨(R u113 Z2928 113),(R Z7291 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4426 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u60 Z2250 60),(R Z6168 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7722 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z525,Z4595,Z525,Z525⟩,⟨(R u93 Z1535 93),(R Z5540 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨Z962,(R Z5226 u79 79),Z962,Z962⟩,⟨Z1824,(R Z5661 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6860,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4270 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z5357,Z1194,Z1194⟩,⟨(R u45 Z2090 45),Z5842,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2990,Z7522,Z2990,Z2990⟩⟩,⟨⟨(R u8 Z309 8),(R Z4483 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1409,(R Z5457 u96 96),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,(R Z7750 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4644 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3579⟩,⟨⟨Z993,(R Z5249 u79 79),Z993,Z993⟩,⟨Z1847,(R Z5700 u112 112),Z1847,Z1847⟩,⟨(R u120 Z2763 120),Z6929,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4322,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5377 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6000,Z2170,Z2170⟩,⟨Z3011,(R (R Z7551 u64 64) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4523 u96 96) u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u76 Z1453 76),(R (R Z5483 u103 103) u112 112),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6428,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u120 Z3292 120),(R Z7799 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z750,(R Z4704 u112 112),Z750,Z750⟩,⟨Z1736,(R Z5598 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6723,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨Z1009,(R (R Z5277 u79 79) u103 103),Z1009,Z1009⟩,⟨(R u45 Z1873 45),(R (R Z5725 u96 96) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2801,Z7029,Z2801,Z2801⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4380 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z5403 u112 112),Z1341,Z1341⟩,⟨Z2210,Z6084,Z2210,Z2210⟩,⟨(R Z3050 u124 124),Z7688,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4551 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5516 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3355,(R (R Z7829 u64 64) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z922,(R Z5208 u79 79),Z922,Z922⟩,⟨Z1786,Z5624,Z1786,Z1786⟩,⟨(R u113 Z2612 113),(R Z6832 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩,⟨⟨(R Z1041 u88 88),(R (R Z5305 u79 79) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1947,Z5755,Z1947,Z1947⟩,⟨(R u120 Z2868 120),(R Z7130 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4200 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4208 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),Z5315,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z5768,Z1960,Z1960⟩,⟨(R u120 Z2877 120),(R Z7155 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u8 Z160 8),(R Z4392 u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1350,Z5418,Z1350,Z1350⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨(R u60 Z3060 60),(R Z7698 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4562,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1500,(R Z5524 u103 103),Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),Z6548,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3413,Z7844,Z3413,Z3413⟩⟩,⟨⟨Z928,(R Z5213 u79 79),Z928,Z928⟩,⟨Z1800,(R Z5633 u112 112),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6840,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4235 u79 79) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z5339,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2002,(R Z5810 u112 112),Z2002,Z2002⟩,⟨Z2946,(R Z7381 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z281 78),Z4447,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1390,Z5442,Z1390,Z1390⟩,⟨(R u45 Z2298 45),Z6204,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),Z4616,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1556 29),(R Z5551 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6612,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨Z971,(R Z5233 u79 79),Z971,Z971⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨Z2731,Z6871,Z2731,Z2731⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4280,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),(R Z5364 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5856 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),(R Z7532 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4496 u112 112),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1414,(R Z5465 u103 103),Z1414,Z1414⟩,⟨Z2329,Z6276,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R Z7769 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4656 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩,⟨⟨Z998,(R Z5256 u79 79),Z998,Z998⟩,⟨Z1856,(R Z5710 u96 96),Z1856,Z1856⟩,⟨(R u120 Z2771 120),Z6984,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4343,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z5384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),Z6020,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R Z7587 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z406,(R Z4529 u96 96),Z406,Z406⟩,⟨(R u29 Z1472 29),Z5493,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z6448 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7806,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4731,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5603 u96 96) u112 112),Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z6741 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3644⟩,⟨⟨Z1024,(R Z5284 u79 79),Z1024,Z1024⟩,⟨(R u109 Z1906 109),(R Z5732 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2811 u56 56),Z7082,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4215 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5320,Z1095,Z1095⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7207,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4416,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨(R Z2239 u108 108),Z6136,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3067 60),Z7709,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4568,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6564,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3424⟩,⟨⟨Z933,(R (R Z5217 u79 79) u112 112),Z933,Z933⟩,⟨(R Z1817 u103 103),(R Z5646 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u56 56),Z6848,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4248 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),(R Z5344 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2037 8),(R Z5821 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u60 Z2959 60),Z7493,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 Z291 78),Z4462,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z6216,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z7735,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4623 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5557,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z6628 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩,⟨⟨Z985,(R Z5238 u79 79),Z985,Z985⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨Z2751,(R Z6882 u64 64),Z2751,Z2751⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4296 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5368 u96 96) u112 112),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2150,Z5960,Z2150,Z2150⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4512,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1426 60),Z5471,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2334 45),(R Z6292 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3245,(R Z7778 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4675 u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1865 u108 108),(R Z5716 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2775 120),Z6998,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4352 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R Z5390 u103 103),Z1321,Z1321⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3043,(R Z7611 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4535 u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R Z5501 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6508 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3331,(R Z7818 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z883,(R Z5196 u79 79),Z883,Z883⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u49 Z2589 49),Z6801,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3651⟩,⟨⟨Z1031,(R (R Z5291 u79 79) u103 103),Z1031,Z1031⟩,⟨Z1925,(R (R Z5738 u96 96) u112 112),Z1925,Z1925⟩,⟨(R u120 Z2818 120),Z7087,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4220 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z5326,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1974,(R Z5795 u103 103),Z1974,Z1974⟩,⟨(R u49 Z2895 49),(R Z7265 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z194,Z4423,Z194,Z194⟩,⟨Z1360,Z5431,Z1360,Z1360⟩,⟨(R u60 Z2245 60),Z6156,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7715 u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4588,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5535 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2502 49),Z6580,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩,⟨⟨Z958,(R Z5223 u79 79),Z958,Z958⟩,⟨Z1821,(R Z5656 u96 96),Z1821,Z1821⟩,⟨(R u120 Z2667 120),(R Z6855 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,Z5353,Z1187,Z1187⟩,⟨(R u120 Z2068 120),(R (R Z5830 u103 103) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2979,Z7519,Z2979,Z2979⟩⟩,⟨⟨(R u8 Z302 8),Z4468,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1406,(R Z5454 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z6232 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7747 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4631 u103 103) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1592 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R Z6644 u108 108),Z2522,Z2522⟩,Z3564⟩,⟨⟨(R u24 Z990 24),(R Z5245 u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1837,(R Z5686 u103 103),Z1837,Z1837⟩,⟨(R Z2756 u56 56),(R Z6900 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5374 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2157,Z5988,Z2157,Z2157⟩,⟨(R u60 Z3006 60),(R Z7545 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4518 u96 96),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1441,(R Z5476 u112 112),Z1441,Z1441⟩,⟨(R u109 Z2361 109),Z6416,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,(R Z7795 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z746 u16 16),Z4691,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z5590 u103 103),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨(R u24 Z1006 24),(R (R Z5266 u79 79) u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1869 u108 108),(R (R Z5720 u96 96) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,(R Z7019 u108 108),Z2780,Z2780⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4368,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1329,(R Z5398 u112 112),Z1329,Z1329⟩,⟨Z2204,Z6072,Z2204,Z2204⟩,⟨(R Z3047 u124 124),(R Z7622 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z479,(R Z4547 u96 96),Z479,Z479⟩,⟨(R u93 Z1488 93),Z5512,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,(R Z7825 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z906,(R (R Z5203 u79 79) u112 112),Z906,Z906⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6829,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3677⟩,⟨⟨(R Z1038 u88 88),(R (R Z5298 u79 79) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,(R (R Z5746 u96 96) u112 112),Z1940,Z1940⟩,⟨Z2831,Z7093,Z2831,Z2831⟩,(R Z4195 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4228 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5332 u103 103),Z1140,Z1140⟩,⟨Z1987,Z5801,Z1987,Z1987⟩,⟨(R u113 Z2933 113),Z7312,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4434,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R Z5435 u103 103),Z1380,Z1380⟩,⟨(R u60 Z2254 60),Z6184,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7724,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z530,Z4596,Z530,Z530⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5541 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2508 113),Z6596,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z967,(R (R Z5227 u79 79) u103 103),Z967,Z967⟩,⟨Z1825,(R Z5662 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2693 49),(R Z6862 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4272 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),(R Z5358 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5845 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z7523,Z2991,Z2991⟩⟩,⟨⟨(R u8 Z310 8),(R Z4484 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1410,(R Z5458 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z7751 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z599 76),(R Z4647 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5567 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨(R u24 Z994 24),(R (R Z5250 u79 79) u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1848,(R Z5701 u112 112),Z1848,Z1848⟩,⟨(R u120 Z2764 120),Z6950,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4326 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5380,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R Z6004 u108 108),Z2179,Z2179⟩,⟨Z3015,(R Z7556 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4524 u96 96) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5487 u103 103),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6432,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7800 u108 108),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4706 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z5599 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6724 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩,⟨⟨Z1017,(R Z5278 u79 79),Z1017,Z1017⟩,⟨(R u45 Z1885 45),(R (R Z5726 u96 96) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2803,Z7031,Z2803,Z2803⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4382,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1342,Z5406,Z1342,Z1342⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z3051,(R Z7690 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4552 u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6540,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (R Z7831 u64 64) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z923,(R Z5209 u79 79),Z923,Z923⟩,⟨Z1787,(R Z5625 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3707⟩,⟨⟨Z1042,(R (R Z5306 u79 79) u112 112),Z1042,Z1042⟩,⟨Z1948,Z5760,Z1948,Z1948⟩,⟨(R u120 Z2869 120),(R Z7145 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4203 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4210 u79 79) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R Z5316 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z5769 u112 112),Z1962,Z1962⟩,⟨(R u120 Z2878 120),(R (R Z7157 u64 64) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4396,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1353,Z5419,Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3061 60),Z7699,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z495,Z4564,Z495,Z495⟩,⟨(R u29 Z1501 29),Z5526,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,Z7846,Z3417,Z3417⟩⟩,⟨⟨Z930,(R (R Z5214 u79 79) u103 103),Z930,Z930⟩,⟨(R Z1813 u103 103),(R Z5638 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R Z6841 u108 108),Z2626,Z2626⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4236 u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R Z5341 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u60 Z2947 60),(R (R Z7382 u64 64) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4450 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1391,(R Z5443 u96 96),Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z6207 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7732 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),Z4618,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1557 29),Z5552,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6616,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z979,(R Z5234 u79 79),Z979,Z979⟩,⟨Z1830,(R Z5672 u103 103),Z1830,Z1830⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R (R Z5365 u96 96) u103 103),Z1200,Z1200⟩,⟨Z2133,Z5862,Z2133,Z2133⟩,⟨(R Z2996 u124 124),Z7533,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4507,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 Z1417 60),Z5466,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),Z6280,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R Z7775 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4667,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3596⟩,⟨⟨Z999,(R Z5257 u79 79),Z999,Z999⟩,⟨Z1857,(R Z5711 u96 96),Z1857,Z1857⟩,⟨(R u120 Z2772 120),(R Z6985 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4347,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z5385 u112 112),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z6024,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,(R Z7590 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u1 Z408 1),(R Z4530 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z5494 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,(R Z7807 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5606 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z6747 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3645⟩,⟨⟨Z1025,(R (R Z5285 u79 79) u103 103),Z1025,Z1025⟩,⟨(R u109 Z1917 109),(R (R Z5733 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2812 u56 56),Z7084,(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4216 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),Z5321,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1969,(R Z5789 u103 103),Z1969,Z1969⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7245,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4418,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1357,Z5425,Z1357,Z1357⟩,⟨(R Z2240 u108 108),Z6140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3068 60),Z7710,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4583,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),(R Z5532 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z6568 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3427⟩,⟨⟨Z934,(R Z5220 u79 79),Z934,Z934⟩,⟨Z1818,(R Z5653 u96 96),Z1818,Z1818⟩,⟨(R u120 Z2660 120),(R Z6849 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4250 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),Z5345,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2039 8),(R Z5822 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z2962 60),(R Z7500 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z293 78),Z4463,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1396,(R Z5449 u112 112),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R Z7740 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,(R Z4624 u103 103),Z554,Z554⟩,⟨(R u29 Z1568 29),Z5558,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z6632 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨Z986,(R (R Z5239 u79 79) u103 103),Z986,Z986⟩,⟨Z1834,Z5679,Z1834,Z1834⟩,⟨Z2752,Z6887,Z2752,Z2752⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5371 u96 96),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2151,Z5964,Z2151,Z2151⟩,⟨(R u60 Z3000 60),Z7542,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4513 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1428 60),Z5472,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2335 45),(R Z6400 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3246,(R Z7780 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4676 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1725,(R Z5587 u96 96),Z1725,Z1725⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩,⟨⟨Z1003,(R (R Z5261 u79 79) u96 96),Z1003,Z1003⟩,⟨(R Z1866 u108 108),(R (R Z5717 u96 96) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2776 120),(R Z7002 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4363,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,(R Z5395 u103 103),Z1322,Z1322⟩,⟨Z2197,Z6060,Z2197,Z2197⟩,⟨Z3044,(R Z7612 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4536 u96 96) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1484 93),(R Z5502 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6512,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3333,(R Z7819 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z894,(R (R Z5197 u79 79) u96 96),Z894,Z894⟩,⟨Z1761,(R Z5612 u112 112),Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z6803,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3668⟩,⟨⟨Z1035,(R Z5292 u79 79),Z1035,Z1035⟩,⟨Z1930,(R Z5741 u96 96),Z1930,Z1930⟩,⟨(R u120 Z2820 120),(R Z7088 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4223 u79 79) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),Z5328,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4424,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z5432 u96 96),Z1368,Z1368⟩,⟨Z2247,Z6160,Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7717 u64 64) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4591 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1533 93),(R Z5536 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z959,(R (R Z5224 u79 79) u96 96),Z959,Z959⟩,⟨Z1822,(R Z5657 u96 96),Z1822,Z1822⟩,⟨(R u120 Z2673 120),(R Z6856 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,Z5354,Z1191,Z1191⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5831 u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2982,Z7520,Z2982,Z2982⟩⟩,⟨⟨(R u8 Z305 8),(R Z4470 u96 96),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1407,(R Z5455 u96 96),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,(R Z7748 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4632 u103 103) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1594 93),(R Z5564 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6648 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3566⟩,⟨⟨Z991,(R Z5246 u79 79),Z991,Z991⟩,⟨Z1838,(R Z5693 u112 112),Z1838,Z1838⟩,⟨(R Z2757 u56 56),Z6914,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5375,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2158,Z5992,Z2158,Z2158⟩,⟨(R u60 Z3007 60),(R Z7546 u108 108),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4519 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1442 76),(R Z5481 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6420,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3261,(R Z7797 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z747 u16 16),(R Z4702 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1733,(R Z5593 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R Z6712 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨(R u24 Z1007 24),(R (R Z5267 u79 79) u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1870 u108 108),(R Z5723 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2785,Z7024,Z2785,Z2785⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z5401,Z1330,Z1330⟩,⟨Z2205,(R Z6076 u108 108),Z2205,Z2205⟩,⟨(R Z3048 u124 124),Z7625,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4548 u96 96),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1489 93),(R Z5513 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6528,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3351,(R (R Z7826 u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z907,(R Z5206 u79 79),Z907,Z907⟩,⟨Z1770,(R Z5620 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6830,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3679⟩,⟨⟨Z1039,(R Z5301 u79 79),Z1039,Z1039⟩,⟨Z1943,(R Z5752 u96 96),Z1943,Z1943⟩,⟨(R Z2839 u103 103),Z7120,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4231 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z5333,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R Z5802 u112 112),Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z7350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4435,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1382,Z5436,Z1382,Z1382⟩,⟨(R u60 Z2256 60),Z6192,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7725,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z531,Z4599,Z531,Z531⟩,⟨Z1553,(R Z5543 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z6600 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨Z968,(R Z5228 u79 79),Z968,Z968⟩,⟨Z1826,(R Z5664 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R Z6863 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4273,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),Z5361,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5846 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z7524 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z318,Z4488,Z318,Z318⟩,⟨Z1411,(R (R Z5459 u96 96) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6264,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R Z7753 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4648 u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3585⟩,⟨⟨(R u24 Z995 24),(R Z5251 u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1850,Z5707,Z1850,Z1850⟩,⟨Z2768,Z6951,Z2768,Z2768⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4328 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z5381,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨Z3016,Z7559,Z3016,Z3016⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4526 u96 96),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1468 29),Z5488,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨Z3317,(R Z7801 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4707 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R (R Z5600 u96 96) u103 103),Z1750,Z1750⟩,⟨Z2575,Z6728,Z2575,Z2575⟩,Z3639⟩,⟨⟨Z1018,(R Z5279 u79 79),Z1018,Z1018⟩,⟨(R u45 Z1886 45),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2807,(R Z7035 u64 64),Z2807,Z2807⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,(R Z5410 u112 112),Z1344,Z1344⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨(R u60 Z3054 60),Z7691,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4556,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1495 93),(R Z5521 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6541 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7832 u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z924,(R Z5210 u79 79),Z924,Z924⟩,⟨Z1788,(R (R Z5627 u103 103) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6836,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3708⟩,⟨⟨Z1065,(R Z5312 u79 79),Z1065,Z1065⟩,⟨Z1950,(R Z5762 u103 103),Z1950,Z1950⟩,⟨(R u120 Z2871 120),Z7149,(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4204 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29710 ok29710)
