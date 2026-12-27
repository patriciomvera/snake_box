import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s35960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 131403384971407) (lf 1144014369366392848) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 16845766664) (lf 16309199059) (lf 16309199059)) (node (lf 7584211047) (lf 1153035863346249742) (lf 7584211047) (lf 7584211047))) (node (node (lf 909820592747806859) (lf 3473755) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135252212596902) (lf 138549740404776) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056395) (lf 138000521805862) (lf 2056395) (lf 2056395)) (node (lf 16577896691) (lf 1062939679261130788) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 107214463729699) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 810743596881182766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130537662861443182) (lf 7315693605) (lf 7315693605)) (node (lf 136905775440055) (lf 1071984266475061352) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1044931881915957412) (lf 14362894422) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 1135007169977778230) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 1107999865461932040) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304358953199) (lf 1153055660864077932) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1080976068271767568) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 138000521592844) (lf 16443482325) (lf 16443482325)) (node (lf 132507192058031) (lf 936838887815544854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516139) (lf 8855392010868080934952) (lf 516139) (lf 516139)) (node (lf 138553297895628) (lf 138004279984232) (lf 138553297895628) (lf 138553297895628)) (node (lf 66528305913909) (lf 96768163774502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413499013) (lf 878297596123529256) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9371846805035894243374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 108856348934152) (lf 7986815079) (lf 7986815079)) (node (lf 66528440393833) (lf 1071971067906097208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 139651667968076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059)) (lf 141304157634800))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 7822194198753371848744) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 16844505108) (lf 16577650887) (lf 16577650887)) (node (lf 1657386792662171728) (lf 17181310998) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851340) (lf 3506545) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499765) (lf 98967589650476) (lf 499765) (lf 499765)) (node (lf 193520556802128) (lf 1130512371275055172) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905641074869) (lf 8560181054193896308774) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88859811120685952352403462) (lf 11544059948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 12080382004) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 936839987327189000) (lf 16577781959) (lf 16577781959)) (node (lf 17249018101) (lf 8781587035567761784900) (lf 17249018101) (lf 17249018101))) (node (node (lf 97318390243469) (lf 139651063988320) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879407022094) (lf 136355548954736) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 110016824881924623630630988) (lf 140746884055052) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211529))) (node (node (node (lf 108862792384647) (lf 3490125) (lf 108862792384647) (lf 108862792384647)) (node (lf 134153036538020) (lf 7379517376979811090472) (lf 134153036538020) (lf 134153036538020)) (node (lf 1007709) (lf 16844783638) (lf 1007709) (lf 1007709)) (node (lf 141303419347153) (lf 140751447654422) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1252047976952643590) (lf 3219847) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564847) (lf 11543511084) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1130533262801600592) (lf 1892547) (lf 1892547)) (node (lf 66528440279127) (lf 134152230699064) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 22542605918217) (lf 13087719478) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 134148203675656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 114852565098911132447113276) (lf 1153056757825585222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 61026049810471) (lf 1116987273641295888) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 963886874932985940) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 738668407972724750) (lf 132507057627309) (lf 132507057627309)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3244331) (lf 548871) (lf 548871)) (node (lf 8781442908838841073806) (lf 14362001424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 138002668584968) (lf 16309182611) (lf 16309182611)) (node (lf 7584210991) (lf 11811618836) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167489035) (lf 3375457) (lf 5167489035) (lf 5167489035)) (node (lf 66524279136309) (lf 7896107275837910876200) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741)) (node (lf 16577880243) (lf 7674728330355460833316) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 286736) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 9150404811357684154414) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 140754334679156) (lf 15906709733) (lf 15906709733)) (node (lf 135805995245751) (lf 140753461706862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400875) (lf 1597536) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 116561655005256) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835670185) (lf 1108015258624950280) (lf 136904835670185) (lf 136904835670185)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 7717937171) (lf 1117009263874179088) (lf 7717937171) (lf 7717937171)) (node (lf 65426781003847) (lf 1130517865075179532) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374758) (lf 891803990382395414) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1140973579) (lf 3309929) (lf 1140973579) (lf 1140973579)) (node (lf 1548467) (lf 963862685677174824) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 138005219508342) (lf 8523620447) (lf 8523620447)) (node (lf 112434528969722038816768052) (lf 1098975077242667046) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526040113757855906) (lf 900812289282998307) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 8855392014166615818286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 114354578178056) (lf 7449927751) (lf 7449927751)) (node (lf 1693419988264583272) (lf 1062977062656868408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 59926403915789) (lf 112161125564492) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432455) (lf 136353669906516) (lf 5436432455) (lf 5436432455)) (node (lf 9224444023324234301610) (lf 792724803277864972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 93089501971846011145191444) (lf 9297933724652820332584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761493) (lf 16844783636) (lf 1761493) (lf 1761493)) (node (lf 141303419363565) (lf 891820483057057814) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 3228021) (lf 1543675923) (lf 1543675923)) (node (lf 1024061) (lf 9371756731943835041836) (lf 1024061) (lf 1024061)) (node (lf 827459) (lf 1130534361507938372) (lf 827459) (lf 827459)) (node (lf 134705544077493) (lf 9002947947960004640806) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100616656707719) (lf 1135014320024813612) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530700077006856) (lf 139650057355316) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 107763951239176) (lf 1908841) (lf 1908841)) (node (lf 2056315) (lf 1153049061109858372) (lf 2056315) (lf 2056315))) (node (node (lf 103915460010125) (lf 11274616848) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 139654620758136) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623227781164) (lf 8707800028486463782924) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3195149))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508503) (lf 819747497601056808) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 138004279394326) (lf 680011) (lf 680011)) (node (lf 141303419314353) (lf 140753863868438) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 156134677839884) (lf 3441021) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 139649520484396) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130538760359821392) (lf 1925283) (lf 1925283)) (node (lf 65428660084791) (lf 936856486444400708) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727112241161) (lf 1116999922186387510) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 136351656640566) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 1044942872669356040) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 139104664527069) (lf 9076861048134287851600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11142328850567594852390) (lf 954858784151683088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192721) (lf 9372062998708729348180) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 9076545759876487626766) (lf 139104127393965) (lf 139104127393965)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 97318524526761) (lf 16912449552) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135158293) (lf 138005084798984) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735143) (lf 891820483057057812) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 1405189058262908980) (lf 9298059825442386935848) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389369941) (lf 1130537658029604902) (lf 8389369941) (lf 8389369941)) (node (lf 68727597867123) (lf 8781587017975575740452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274378863047984037892) (lf 112163272884240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 116559910174766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 936825693675814920) (lf 16443613413) (lf 16443613413)) (node (lf 135805189939383) (lf 936856480001851448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7181033515) (lf 16643981347) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323589) (lf 138551887888456) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 792711609138135052) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 141304359002353))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 1135039055815114768) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 1130537656284774412) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144046262788341934) (lf 1071947978161569814) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 1564843) (lf 1144006672785342504) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 138001997414456) (lf 17114587351) (lf 17114587351)) (node (lf 139104664576213) (lf 936839987327336486) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368103) (lf 954870334661230632) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 100067638165556) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 891802890870751240) (lf 6912794663) (lf 6912794663)) (node (lf 1693419988130267192) (lf 140753863868472) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 11068532865973856010252) (lf 1135019269370642508) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449698375) (lf 131955757547606) (lf 7449698375) (lf 7449698375)) (node (lf 68726792478797) (lf 1044931879969292300) (lf 68726792478797) (lf 68726792478797)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 98967321215016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711852233) (lf 138004279394324) (lf 16711852233) (lf 16711852233)) (node (lf 132507192074449) (lf 1062958370958917654) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3556941843) (lf 3277175) (lf 3556941843) (lf 3556941843)) (node (lf 138551150149804) (lf 819749696624312364) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 1130517868967493702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9150688575524852891828) (lf 9076861025044543668262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 127005875364007) (lf 13087653934) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 9298077846437966217268) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 130853695766536) (lf 66528037642341) (lf 66528037642341)) (node (lf 2072827) (lf 8707800060372300988486) (lf 2072827) (lf 2072827))) (node (node (lf 6936768500368374268044) (lf 1080956277062172688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965257) (lf 1080973869248675912) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639757) (lf 1153035863212032012) (lf 139104127639757) (lf 139104127639757)) (lf 3457297))) (node (node (node (lf 9740205152082650513412) (lf 3424597) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 9371765736944066543656) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 138005219033110) (lf 1810643) (lf 1810643)) (node (lf 9445818464107210014896) (lf 8560036937906308562980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1279072875734794252) (lf 3359103) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1614019) (lf 9150503889449974857772) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130537662458789992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 113038991888536552793096246) (lf 1044943977013116998) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57728185999369) (lf 13691543628) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 8855337975369133785142) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 936857579513495560) (lf 132506789404841) (lf 132506789404841)) (node (lf 9445872513899808129212) (lf 1153055658985029712) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318524510375) (lf 1135006070465789968) (lf 97318524510375) (lf 97318524510375)) (node (lf 16107839692) (lf 1135043453861691488) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007368015970476) (lf 140749300678670) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 97318457409704) (lf 1135017065582231568) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308438262509879316) (lf 137998104690700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 110621361578709332567834670) (lf 140751447654420) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 499763) (lf 8855355982071061905448) (lf 499763) (lf 499763)) (node (lf 1024093) (lf 16845766712) (lf 1024093) (lf 1024093)) (node (lf 68727597867109) (lf 8707908128071660404772) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95119098552453) (lf 131954482479120) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839069255) (lf 136351119769646) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 78069083783176) (lf 16443547813) (lf 16443547813)) (node (lf 9150697582724241866934) (lf 1044943972181000248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15772000427) (lf 17046683683) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 13690994764) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 1044912086343385100) (lf 7449976939) (lf 7449976939)) (lf 1157564759124410608))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 6641602578033813061672) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 138000521609230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946257) (lf 107763951239190) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 3375473) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056363) (lf 9298275998224501112872) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 138004682096696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104933028053) (lf 1098969576328593446) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88858040197222780681601030) (lf 1116999921246863400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 109963242962996) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 140748494503944) (lf 15638257831) (lf 15638257831)) (node (lf 141303956300009) (lf 9002902928456405270596) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879407054918) (lf 16107044960) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68727060930637) (lf 140749300662284) (lf 68727060930637) (lf 68727060930637)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574692) (lf 810740298346299432) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136353804878024) (lf 138005219033108) (lf 136353804878024) (lf 136353804878024)) (node (lf 132507191877809) (lf 140750776483862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981059645083369476) (lf 3424633) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341871) (lf 109962706092076) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1130537660177088582) (lf 1876163) (lf 1876163)) (node (lf 69827109511283) (lf 114361021104184) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8486322021408760414342) (lf 918841538447507508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 1135006070466150452) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 108856349229064) (lf 66528037642313) (lf 66528037642313)) (node (lf 2072701) (lf 1153035867104346182) (lf 2072701) (lf 2072701))) (node (node (lf 8707709974640019669132) (lf 810742494416699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965201) (lf 9150539935839179931724) (lf 7583965201) (lf 7583965201)) (node (lf 132507057823949) (lf 882783596853772302) (lf 132507057823949) (lf 132507057823949)) (lf 3277077))) (node (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 117659019165736) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 137999715598372) (lf 1827019) (lf 1827019)) (node (lf 9445818463007429755056) (lf 1044931881579905060) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 303139) (lf 3473791) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181)) (node (lf 140204444672231) (lf 1071971072335528016) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 128104984289447) (lf 14228676692) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 8855401025763917086774) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 1044949469739221000) (lf 136905372803301) (lf 136905372803301)) (node (lf 14093884496544902529086) (lf 1153055660595642472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 97318524477583) (lf 918834384642424848) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 16844488712) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 140747018272782) (lf 69826572574827) (lf 69826572574827)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 13422362640) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 16844783624) (lf 14295916691) (lf 14295916691)) (node (lf 62129856897071) (lf 1153049057485979662) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 135252682399910) (lf 139649252048936) (lf 135252682399910) (lf 135252682399910)) (node (lf 1126021967398977738) (lf 137999849816102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16443662547) (lf 1098968476816965668) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 107213926793232) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1130538762373087342) (lf 7852564549) (lf 7852564549)) (node (lf 136905775308983) (lf 140753059053672) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127554691580068) (lf 786467) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082885) (lf 1144014369366736950) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 140751447654408) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304358887647) (lf 1153056760375722092) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597579) (lf 3506485) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 1117004865827602448) (lf 3691421747) (lf 3691421747)) (node (lf 16443416773) (lf 137998104985612) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735727) (lf 96768163627030) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112161729912970) (lf 3211625) (lf 112161729912970) (lf 112161729912970)) (node (lf 417835) (lf 9150539916047970631720) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 138004548419692) (lf 1826911) (lf 1826911)) (node (lf 68727329300565) (lf 936845490657034278) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 125906229502117) (lf 819747502097350696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 918829987938271278) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 114354578161672) (lf 7047274567) (lf 7047274567)) (node (lf 66528440393785) (lf 1098992666072973368) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 117661971955796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 8560027917512914272268) (lf 16040943819) (lf 16040943819)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 774711501327269928) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 137999715434516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1657386792662138960) (lf 108856349229078) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851336) (lf 3539313) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1130517868833275972) (lf 843877) (lf 843877)) (node (lf 139104664461525) (lf 8560226090190170095654) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100617059377319) (lf 13087637548) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532530700077023300) (lf 131953475846196) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781927) (lf 1044926379994693640) (lf 16577781927) (lf 16577781927)) (node (lf 16712114409) (lf 9002947964452679057476) (lf 16712114409) (lf 16712114409))) (node (node (lf 130304007577765) (lf 1117024662070427760) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879004368910) (lf 138554572243056) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 110016382146554406048989228) (lf 7674728317161321299980) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260681))) (node (node (node (lf 22541129293831) (lf 3359055) (lf 22541129293831) (lf 22541129293831)) (node (lf 1499191) (lf 7527091329569755938856) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 138001863180310) (lf 778323) (lf 778323)) (node (lf 141303419347121) (lf 140753058463766) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252047979033059346) (lf 3375485) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 17114325167) (lf 131952938975276) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1071971068778758224) (lf 1892515) (lf 1892515)) (node (lf 66528440148023) (lf 135251742343224) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57727112241189) (lf 900827140072210486) (lf 57727112241189) (lf 57727112241189)) (node (lf 630859) (lf 117659958689846) (lf 630859) (lf 630859)) (node (lf 108807751488355205487820840) (lf 17180327944) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224719085) (lf 8781695128555888640080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 61026049810447) (lf 1135001672419213328) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 1117009263874277460) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 7674584203072756809742) (lf 139104127590605) (lf 139104127590605)) (lf 3293463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 786448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 138004279394312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735147) (lf 114361021104148) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140957189) (lf 3408225) (lf 1140957189) (lf 1140957189)) (node (lf 66524279136297) (lf 900812290893873192) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 16309182643) (lf 7674737337554715590692) (lf 16309182643) (lf 16309182643))) (node (node (lf 29140078370853) (lf 1335312) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 9371765740242601426990) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 140754334695542) (lf 16443580645) (lf 16443580645)) (node (lf 140204310323415) (lf 140753864360052) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3154485291) (lf 16107044899) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 140753461166088) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 1135023662652096528) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 1130531059214909452) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372026984762366017710) (lf 936839987327189014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973575) (lf 3342697) (lf 1140973575) (lf 1140973575)) (node (lf 1548459) (lf 9150548923247225389096) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 17181311099) (lf 778327) (lf 778327)) (node (lf 139104933028083) (lf 1107982276497424422) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8412490009117514285188) (lf 900827139132686376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 9371900848231422787630) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 747687700647411720) (lf 7449927719) (lf 7449927719)) (node (lf 13872496543863466164280) (lf 140753058463800) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11068316684945203691532) (lf 112163273048140) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449747527) (lf 138552693194836) (lf 7449747527) (lf 7449747527)) (node (lf 1941613) (lf 96766418944012) (lf 1941613) (lf 1941613)) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 95668786282536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 138001863180308) (lf 16711868617) (lf 16711868617)) (node (lf 132507192107217) (lf 936856480001851414) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570207763) (lf 3342709) (lf 5570207763) (lf 5570207763)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1130537660042870852) (lf 827427) (lf 827427)) (node (lf 9298276040563618513108) (lf 9076734924254977064998) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 127005875314855) (lf 878300895061114926) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 108863462883336) (lf 66528037642343) (lf 66528037642343)) (node (lf 1024123) (lf 9076861041537218084932) (lf 1024123) (lf 1024123))) (node (node (lf 130304812884133) (lf 900812289282998288) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965261) (lf 139654889193596) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091627) (lf 8781587004781436207116) (lf 139104396091627) (lf 139104396091627)) (lf 3375377))) (node (node (node (lf 9740061023700435124228) (lf 3539279) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007691) (lf 138004547862550) (lf 1007691) (lf 1007691)) (node (lf 132506789224625) (lf 792724804888477732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 156136825323532) (lf 3473789) (lf 156136825323532) (lf 156136825323532)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140754334384208) (lf 1990851) (lf 1990851)) (node (lf 69826975162455) (lf 1044942877501489220) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31338833158153) (lf 1144021519950659638) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1071964470836232200) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9445872513900345131228) (lf 1153051260938453072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11142328842320922066958) (lf 1080959575597105168) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178579145) (lf 1117010363385905238) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 96766553161742) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 132503030849709) (lf 17046683664) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 138005219033096) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 936856480001851412) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5167489029) (lf 3514795) (lf 5167489029) (lf 5167489029)) (node (lf 11511308765289750364200) (lf 9371846801737359360040) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 761941) (lf 1130538757541249062) (lf 761941) (lf 761941)) (node (lf 66528306159669) (lf 9002947946860493013028) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88255274414891845003001860) (lf 116561319460880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 117659421818926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1044912086343319560) (lf 15906676933) (lf 15906676933)) (node (lf 9372063017957968363734) (lf 1044942872669356088) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 90068884478223274941366282) (lf 16644333688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 139651399532616) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 738667307118788620) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 141304358969585))) (node (node (node (lf 1409392645) (lf 3309881) (lf 1409392645) (lf 1409392645)) (node (lf 16308953267) (lf 1144046255204073488) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 140754333827084) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1144045712696983726) (lf 1098969576328445974) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 3342701) (lf 11745222791) (lf 11745222791)) (node (lf 2056383) (lf 9150666016837537234984) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 138002668585016) (lf 1827031) (lf 1827031)) (node (lf 139104664576181) (lf 1044926379994841126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724216359) (lf 107213658783784) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 936838887815544840) (lf 16040927463) (lf 16040927463)) (node (lf 141303956300021) (lf 140753998102584) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 97318390292645) (lf 1144026468625399884) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449698319) (lf 136353804124246) (lf 7449698319) (lf 7449698319)) (node (lf 68726792478765) (lf 1062946278478807052) (lf 68726792478765) (lf 68726792478765)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 7379508369780556333096) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745097) (lf 138004547862548) (lf 1745097) (lf 1745097)) (node (lf 132507192074417) (lf 1071965570347876374) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5704425491) (lf 3342711) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 9298262528114529304756) (lf 1153052357631524902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6715398561535624495238) (lf 12080021539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 954862083492184116) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454227529) (lf 134152230699016) (lf 62129454227529) (lf 62129454227529)) (node (lf 2089211) (lf 8781587036667273412678) (lf 2089211) (lf 2089211))) (node (node (lf 8707709976289488486564) (lf 1116985074618007568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416017) (lf 9372026963314640552008) (lf 5436416017) (lf 5436416017)) (node (lf 139104127639725) (lf 9076861010750892507148) (lf 139104127639725) (lf 139104127639725)) (lf 3490065))) (node (node (node (lf 9740205152083120300038) (lf 3539285) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407855654) (lf 109962437656616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 17181925398) (lf 1810635) (lf 1810635)) (node (lf 8892402629997261095088) (lf 1153012775078117412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1564815) (lf 3383707) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130538761970434152) (lf 1876069) (lf 1876069)) (node (lf 113039213249465437307715638) (lf 140750777352262) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10920724715757726105608) (lf 13691805772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928551710733) (lf 9150485880549023481910) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 1044943972181000200) (lf 136904835915977) (lf 136904835915977)) (node (lf 9335178535360133824700) (lf 1153056758496673872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 97318524510351) (lf 1144013269854748688) (lf 97318524510351) (lf 97318524510351)) (node (lf 16107839688) (lf 1144050653250650208) (lf 16107839688) (lf 16107839688)) (node (lf 9298226494919463764140) (lf 936826793187803150) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 131953275027628) (lf 1144024264971190288) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916741) (lf 137998104707084) (lf 14295916741) (lf 14295916741)) (node (lf 140203907735787) (lf 1108015258624950292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 499755) (lf 9150503887250951602216) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 138001864065092) (lf 14832804045) (lf 14832804045)) (node (lf 68727597867093) (lf 9076861023945032040484) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125905692598437) (lf 136352529055760) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 138550143057966) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 1044913185854963720) (lf 15369543845) (lf 15369543845)) (node (lf 9372063017957162926262) (lf 140750776483896) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745452171) (lf 17046986878) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 96766418665484) (lf 7315742795) (lf 7315742795)) (lf 141304291885304))) (node (node (node (lf 4630683653) (lf 3473723) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 94569274638376) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 1130511268139532302) (lf 14430134471) (lf 14430134471)) (node (lf 62129856913489) (lf 108863462883350) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898505) (lf 3408241) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065187498) (lf 9372080988917983051816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 193520556818524) (lf 138005084799032) (lf 193520556818524) (lf 193520556818524)) (node (lf 139104933028021) (lf 140748628885542) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952419553314) (lf 1144006672785104936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 112162266251316) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 96768163627016) (lf 16577847527) (lf 16577847527)) (node (lf 17249018103) (lf 1153030369411907652) (lf 17249018103) (lf 17249018103))) (node (node (lf 130303739125925) (lf 117660831187030) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423588385046542) (lf 16643981408) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68727060930605) (lf 936825693676175372) (lf 68727060930605) (lf 68727060930605)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 134153036538034) (lf 9297969753449839362088) (lf 134153036538034) (lf 134153036538034)) (node (lf 778333) (lf 17181925396) (lf 778333) (lf 778333)) (node (lf 141303419347177) (lf 1071971067906097174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292335) (lf 112161729380396) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130538759688732742) (lf 1876131) (lf 1876131)) (node (lf 66528440377431) (lf 127555160834104) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8486322024707295297670) (lf 98966986031156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 9298239976024551850036) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 114354578456584) (lf 66528037642281) (lf 66528037642281)) (node (lf 14020088513050675347548) (lf 9076843028238220197958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8707709976289488437388) (lf 11543085072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 9298113888429124780108) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 891790796242731022) (lf 132507057823917) (lf 132507057823917)) (lf 3326229))) (node (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 104465887019174) (lf 11275075624) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056415) (lf 1130531060825522212) (lf 2056415) (lf 2056415)) (node (lf 1990771) (lf 140749300858916) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 3506559) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1108015258960576620) (lf 7047258149) (lf 7047258149)) (node (lf 140204444672215) (lf 1098992670099800144) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 128104984289445) (lf 14362001443) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 9298122883533751631926) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 1062963868517138440) (lf 132506789388489) (lf 132506789388489)) (node (lf 14093884496544902398014) (lf 1153056760107286632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 131403519221927) (lf 954863182198259728) (lf 131403519221927) (lf 131403519221927)) (node (lf 7718232147) (lf 16844505096) (lf 7718232147) (lf 7718232147)) (node (lf 7584211051) (lf 1153029266276384782) (lf 7584211051) (lf 7584211051)) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 7010555477762724118670) (lf 13690830864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 138001863180296) (lf 16309215443) (lf 16309215443)) (node (lf 8523751535) (lf 9076861011850404134926) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140957195) (lf 3539291) (lf 1140957195) (lf 1140957195)) (node (lf 1107989974220161190) (lf 7527172394363048755240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 16443662515) (lf 1107975676205924388) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 107214061027344) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7896026214343152943150) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 140754334629998) (lf 7852564517) (lf 7852564517)) (node (lf 140204310421719) (lf 1108015262517346412) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127555161366694) (lf 1335392) (lf 127555161366694) (lf 127555161366694)) (node (lf 130306155323595) (lf 9150666024534118629430) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 1062977062656868360) (lf 136905372803241) (lf 136905372803241)) (node (lf 9445881521099734106334) (lf 1153056760912593012) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 3691405331) (lf 1135019264605519888) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773485231) (lf 91263223513110) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112161729912964) (lf 3228009) (lf 112161729912964) (lf 112161729912964)) (node (lf 11585104751533025017898) (lf 9298113868637915480104) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338135) (lf 138004682637422) (lf 6510338135) (lf 6510338135)) (node (lf 68727329300533) (lf 1044931881714122790) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229436549) (lf 11275624488) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 8855355985369596788782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 91262015422472) (lf 7047274535) (lf 7047274535)) (node (lf 66528440295481) (lf 1107999865461932088) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 59926403964965) (lf 954875284275494988) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 14227865684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 9002749775282748817420) (lf 16040943787) (lf 16040943787)) (lf 3187075))) (node (node (node (lf 107763146522757) (lf 3178821) (lf 107763146522757) (lf 107763146522757)) (node (lf 64325255864341) (lf 8855211866882985787432) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150857) (lf 137999849668628) (lf 14430150857) (lf 14430150857)) (node (lf 1657386792527921232) (lf 114354578456598) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250834952) (lf 3506547) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 499757) (lf 8855247897879028072492) (lf 499757) (lf 499757)) (node (lf 876645) (lf 1130531062973005892) (lf 876645) (lf 876645)) (node (lf 139104664461493) (lf 8707800042780114944038) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96218610196615) (lf 918841537910636588) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101424440460528091144) (lf 136351522422836) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15503777959) (lf 140748628738056) (lf 15503777959) (lf 15503777959)) (node (lf 17249018089) (lf 9076734940747651481668) (lf 17249018089) (lf 17249018089))) (node (node (lf 103915728511117) (lf 1135039060579942512) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630434348) (lf 1153029266142167052) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3293449))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339772698647) (lf 7822239234749645635624) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 138001997414422) (lf 778315) (lf 778315)) (node (lf 132507057660081) (lf 1108015258624950294) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238822162438) (lf 3391869) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2089151) (lf 136350985551916) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 1130534362313244752) (lf 1990891) (lf 1990891)) (node (lf 69826975260759) (lf 17181311032) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 876619) (lf 12214599734) (lf 876619) (lf 876619)) (node (lf 108807456308923179341512744) (lf 891820483057057800) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224719069) (lf 1153049061915164752) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 61026049777679) (lf 11677319184) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 1135023662652194900) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 8560027918612425900046) (lf 139104127590573) (lf 139104127590573)) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 16107044880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 138004547862536) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 134152230699028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3020038157) (lf 3440993) (lf 3020038157) (lf 3020038157)) (node (lf 66524279119913) (lf 8855337967672552390696) (lf 66524279119913) (lf 66524279119913)) (node (lf 794717) (lf 1130533259983028262) (lf 794717) (lf 794717)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88253503491431971867082756) (lf 548880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 109962840309806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 76967156219912) (lf 15638241477) (lf 15638241477)) (node (lf 140204310323383) (lf 140753998577782) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3020251147) (lf 16107462768) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 13422559304) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 140753863868424) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 9408965512754617893054))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 1144030862041055248) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907479) (lf 1130533258238197772) (lf 65427317907479) (lf 65427317907479)) (node (lf 1080995317913796782) (lf 1044926379994693654) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154255887) (lf 3178861) (lf 3154255887) (lf 3154255887)) (node (lf 2056381) (lf 1116985074618466344) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 17181925552) (lf 8523604055) (lf 8523604055)) (node (lf 136905641320661) (lf 140749300875302) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8412526037914533249156) (lf 918826688060915747) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1080959575597514798) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 96768029392904) (lf 7986798663) (lf 7986798663)) (node (lf 1693419988264583224) (lf 1108015258624950328) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11068532857727317475340) (lf 1080976073842098252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436399631) (lf 139652204838996) (lf 5436399631) (lf 5436399631)) (node (lf 68727060930667) (lf 891809492638416908) (lf 68727060930667) (lf 68727060930667)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 7379481348182792060968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761481) (lf 138001997414420) (lf 1761481) (lf 1761481)) (node (lf 132507192107185) (lf 936857579513495574) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161436819) (lf 3162487) (lf 14161436819) (lf 14161436819)) (node (lf 16980091061) (lf 7379517379178834346028) (lf 16980091061) (lf 16980091061)) (node (lf 876611) (lf 1130538759554515012) (lf 876611) (lf 876611)) (node (lf 9298276040563618513076) (lf 1153035864956862502) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127004935774343) (lf 11677319203) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512069) (lf 900818887963639860) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 114361021104136) (lf 62129454243913) (lf 62129454243913)) (node (lf 1040507) (lf 1153052359644790852) (lf 1040507) (lf 1040507))) (node (node (lf 130303739076749) (lf 918826688060915728) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 8855355999663247949896) (lf 5436448785) (lf 5436448785)) (node (lf 132507057873101) (lf 9002947933666353479692) (lf 132507057873101) (lf 132507057873101)) (lf 3408145))) (node (node (node (lf 9740205138888510980100) (lf 3162451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 9150404808059149271080) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844770111562) (lf 138004682096662) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141303419117745) (lf 747687701855387684) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 156136825651220) (lf 3506557) (lf 156136825651220) (lf 156136825651220)) (node (lf 614467) (lf 9371846803936382615596) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130533264412213352) (lf 1990819) (lf 1990819)) (node (lf 69826975031351) (lf 140750643134532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57728185999397) (lf 13423108168) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053954476615417994) (lf 139650191573046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803303) (lf 1098986069003108360) (lf 136905372803303) (lf 136905372803303)) (node (lf 9445872513900345131196) (lf 9076870055333542608976) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11142328850567594852366) (lf 12080021520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027423944) (lf 1144031961552781398) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007368016167084) (lf 936845489046421518) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 132503030849705) (lf 1080973869248479248) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879364) (lf 17181925384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7449927727) (lf 936857579513495572) (lf 7449927727) (lf 7449927727))) (node (node (lf 5167751181) (lf 3539297) (lf 5167751181) (lf 5167751181)) (node (lf 1405189058262908968) (lf 7822338313941447966760) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 68727329415253) (lf 9076734923155465437220) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274414894044026257412) (lf 10939531280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 11677728814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 738668406630367240) (lf 15906676901) (lf 15906676901)) (node (lf 9372063017957968363702) (lf 140750642249784) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11745468587) (lf 16912769148) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 116561923440716) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052578913616040) (lf 76969572204556) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 141304224751857))) (node (node (node (lf 2483134469) (lf 3326265) (lf 2483134469) (lf 2483134469)) (node (lf 16308920467) (lf 1135043453861691408) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 137998238924814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1974385) (lf 1107976775717404694) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 3162479) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466539) (lf 9298239969427482083368) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 138004279394360) (lf 2089183) (lf 2089183)) (node (lf 134706483601589) (lf 1062940778772758566) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30239724199943) (lf 1080956277062172707) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 819754094670823476) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044925280483049480) (lf 16577798375) (lf 16577798375)) (node (lf 136905775554793) (lf 7674737355146901635140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318390292621) (lf 116559172075604) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862215) (lf 138552827412566) (lf 7449862215) (lf 7449862215)) (node (lf 68727060930661) (lf 1071953477733564428) (lf 68727060930661) (lf 68727060930661)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3260743) (lf 2617434119) (lf 2617434119)) (node (lf 134702859460773) (lf 7527082322370501181480) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040021) (lf 138004682096660) (lf 2040021) (lf 2040021)) (node (lf 141303419363537) (lf 1098987168514752534) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3556941829) (lf 3375481) (lf 3556941829) (lf 3556941829)) (node (lf 4228309039) (lf 9297978762848117375020) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (node (lf 9298276040562678857908) (lf 107763951239224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8486322024707362447522) (lf 12080930868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012103) (lf 963869282746941492) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 17181310984) (lf 66527500738633) (lf 66527500738633)) (node (lf 2056435) (lf 9002947965552190685254) (lf 2056435) (lf 2056435))) (node (node (lf 8707655931444491223180) (lf 1134999473395925008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7584096337) (lf 9298276015816687157320) (lf 7584096337) (lf 7584096337)) (node (lf 130307900154029) (lf 747675606019391502) (lf 130307900154029) (lf 130307900154029)) (lf 3522833))) (node (node (node (lf 9740205152083120300036) (lf 3359063) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413)) (node (lf 9445818464107209818288) (lf 96768029556772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1826959) (lf 3408255) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 9150548925446248644652) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 140754334580840) (lf 7315726437) (lf 7315726437)) (node (lf 140204444672243) (lf 1044949474571255888) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 97318121824421) (lf 14227767331) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 954863183003811894) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 1098987168514752520) (lf 136904835915945) (lf 136904835915945)) (node (lf 2089087) (lf 9076861061328427384936) (lf 2089087) (lf 2089087))) (node (node (lf 131403519221931) (lf 12214255632) (lf 131403519221931) (lf 131403519221931)) (node (lf 131955422757064) (lf 137998104625160) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007367613317292) (lf 1044913185855307790) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 131953275027624) (lf 954875276826345488) (lf 131953275027624) (lf 131953275027624)) (node (lf 16443416787) (lf 1130494775330652172) (lf 16443416787) (lf 16443416787)) (node (lf 132507192090799) (lf 140753863868436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 94567463469188) (lf 3309923) (lf 94567463469188) (lf 94567463469188)) (node (lf 1007677) (lf 9298077839840896450600) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 138001998282822) (lf 16980353237) (lf 16980353237)) (node (lf 68727597867061) (lf 1153055656032239652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517145063557) (lf 138551552344080) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912925767) (lf 139649654702126) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 140747017928712) (lf 1892455) (lf 1892455)) (node (lf 9372058511608756486326) (lf 1044949469739221048) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15772016811) (lf 17046683715) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 136353133035596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 792723703766220812) (lf 16040960235) (lf 16040960235)) (lf 141304291885296))) (node (node (node (lf 4630814725) (lf 3506491) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 7379472340983537303592) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 1130531059349127182) (lf 16577650899) (lf 16577650899)) (node (lf 62129722695761) (lf 114361021104150) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 138005219033144) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641205973) (lf 7674728331454972461094) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811084653856798556166) (lf 878297596391964716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 116560312827956) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 91263223513096) (lf 16040911047) (lf 16040911047)) (node (lf 16712130793) (lf 8560226106682844512324) (lf 16712130793) (lf 16712130793))) (node (node (lf 130303739125901) (lf 136352529055840) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920481182422974478) (lf 16912449632) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 62129722466349) (lf 1098955282677432332) (lf 62129722466349) (lf 62129722466349)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 134152566751396) (lf 9371756729744811786280) (lf 134152566751396) (lf 134152566751396)) (node (lf 761939) (lf 137999849668630) (lf 761939) (lf 761939)) (node (lf 132507057856721) (lf 1098992666072973334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832446984199) (lf 3473785) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564855) (lf 116559775957036) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 140754334302278) (lf 1925351) (lf 1925351)) (node (lf 69827109511255) (lf 129754184122424) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1384489) (lf 107214464090164) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 109963377180726) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 127550328602632) (lf 62129453998121) (lf 62129453998121)) (node (lf 14020088513050675216444) (lf 1153049061244076102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1433647) (lf 918828887084204048) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1080976068271931468) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091597) (lf 936826793187524622) (lf 139104396091597) (lf 139104396091597)) (lf 3162391))) (node (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 131952670539816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715)) (node (lf 7986913395) (lf 936838887815708708) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 3539327) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9372080991117006307372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1130538762238869612) (lf 7852630117) (lf 7852630117)) (node (lf 140204444672183) (lf 1107999869354557520) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96768366002340) (lf 14362632278) (lf 96768366002340) (lf 96768366002340)) (node (lf 100344827939109294114947140) (lf 9371909859828724056118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1071971067906097160) (lf 132506789388457) (lf 132506789388457)) (node (lf 14093884496544365527102) (lf 9076870070726705397868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 131403519221903) (lf 1116992771199516688) (lf 131403519221903) (lf 131403519221903)) (node (lf 102158438002440724053245970) (lf 137999715434504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856929839) (lf 8707800029585975410702) (lf 62129856929839) (lf 62129856929839)) (lf 3162407))))) (node (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 8781505959783715651750) (lf 14227767312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 138001997414408) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 936838887815544852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3020005387) (lf 3318163) (lf 3020005387) (lf 3020005387)) (node (lf 31339772813353) (lf 7822320299542938452008) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 16577880275) (lf 140748494667812) (lf 16577880275) (lf 16577880275))) (node (node (lf 1466531) (lf 107214463729680) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 819750796135940142) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1130538762775740532) (lf 6778560549) (lf 6778560549)) (node (lf 140204310421687) (lf 140753327489132) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127555161366692) (lf 786499) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912724082829) (lf 112163608428616) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 140753058463752) (lf 132506789159081) (lf 132506789159081)) (lf 9445881521099734106302))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 1144026463994478608) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 882796790993436694) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 9371900844932887904296) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 138005085290612) (lf 794719) (lf 794719)) (node (lf 68727329169461) (lf 1071953479478394918) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641602578041397330052) (lf 13087604776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 954858784957300782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 108856348950536) (lf 7986864231) (lf 7986864231)) (node (lf 66528306077753) (lf 140751447654456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33538124849165) (lf 963882483530252364) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 131955623329876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 9076536751577721241612) (lf 15772246187) (lf 15772246187)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 9150359772062875484200) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868629) (lf 16845766676) (lf 16711868629) (lf 16711868629)) (node (lf 132507192107241) (lf 17180327958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 3178869) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1130533261996294212) (lf 942181) (lf 942181)) (node (lf 139104664330421) (lf 8781587019075087368230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127005338443943) (lf 1080971124496269356) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532530700077023240) (lf 138550545711156) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9076870068535266164902) (lf 11811618824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1153058410315284712) (lf 1153035866970128452) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 130304812916909) (lf 819747494782369808) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448841) (lf 138555109113976) (lf 5436448841) (lf 5436448841)) (node (lf 110016824868412175078228012) (lf 7674737324360576057356) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3326217))) (node (node (node (lf 40133315338245) (lf 3457359) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424767508519) (lf 7896026211044618059816) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 138002668584982) (lf 1007711) (lf 1007711)) (node (lf 141303419314385) (lf 140753461166102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1252047979033059334) (lf 3416479) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1597507) (lf 138550008840236) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1130537660848177232) (lf 1925315) (lf 1925315)) (node (lf 69826975260727) (lf 891820490170613828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57728185999399) (lf 107214598307894) (lf 57728185999399) (lf 57728185999399)) (node (lf 614411) (lf 131953610063926) (lf 614411) (lf 614411)) (node (lf 108807751456828358694338600) (lf 936856480001851400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224653533) (lf 9003074071839315427408) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11142112669538808283150) (lf 918829986595848208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843385361) (lf 1144030862041153620) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 747675607227482126) (lf 130307497500845) (lf 130307497500845)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 16643981328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 138004682096648) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449960495) (lf 114354578456596) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167521805) (lf 3473761) (lf 5167521805) (lf 5167521805)) (node (lf 1405154423445291048) (lf 9150485872852442087464) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044227608610) (lf 1597456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 112161863598126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 96766418583560) (lf 15638241445) (lf 15638241445)) (node (lf 140204310192311) (lf 891820483057057848) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3154468875) (lf 16107724912) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301381) (lf 136352864600136) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 140753998102536) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 141304359002361))) (node (node (node (lf 2483101701) (lf 3211577) (lf 2483101701) (lf 2483101701)) (node (lf 16308936883) (lf 1117024657037197328) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 1062940778772611094) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3154239495) (lf 3195245) (lf 3154239495) (lf 3154239495)) (node (lf 1564851) (lf 1134999473396383784) (lf 1564851) (lf 1564851)) (node (lf 1040479) (lf 138001863180344) (lf 1040479) (lf 1040479)) (node (lf 136905641320629) (lf 891803990382542886) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8412526040113556504708) (lf 918841537642201128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1144009971320225838) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 90163711868936) (lf 7986798631) (lf 7986798631)) (node (lf 1693419988264484920) (lf 140753461166136) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11068532865973856059404) (lf 1117004870861127756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449747471) (lf 14362083414) (lf 7449747471) (lf 7449747471)) (node (lf 62129722712141) (lf 936845488912203788) (lf 62129722712141) (lf 62129722712141)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025196665124454420) (lf 6715425583125804515368) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2040023) (lf 138002668584980) (lf 2040023) (lf 2040023)) (node (lf 141303419363561) (lf 1044943972181000214) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14094319763) (lf 3252619) (lf 14094319763) (lf 14094319763)) (node (lf 16980091053) (lf 7896026213243641315372) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 140754334285892) (lf 942147) (lf 942147)) (node (lf 9298276040563618382004) (lf 1153049059096592422) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100617059360903) (lf 11678277678) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 8855355988668131672116) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 127555160834056) (lf 57731273269289) (lf 57731273269289)) (node (lf 1007731) (lf 8560226107782356140102) (lf 1007731) (lf 1007731))) (node (node (lf 130304812884109) (lf 92365419511824) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223433) (lf 954873078608461896) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873069) (lf 9076734909961325903884) (lf 132507057873069) (lf 132507057873069)) (lf 3440913))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161703) (lf 9297978760649094119464) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827037) (lf 138005084798998) (lf 1827037) (lf 1827037)) (node (lf 9445818464107210014928) (lf 7674593222366639472676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 156136825651212) (lf 3539325) (lf 156136825651212) (lf 156136825651212)) (node (lf 680003) (lf 918828888426643500) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1130534363923857512) (lf 1597603) (lf 1597603)) (node (lf 65427854778423) (lf 936857585956028486) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 57727112224777) (lf 13423370312) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 140750642249736) (lf 132506789404873) (lf 132506789404873)) (node (lf 9445872513900345000124) (lf 1153052360450097232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11142328850567594819598) (lf 1080962874132037648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955422757064) (lf 1144046255204073568) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 1044931880103510030) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 132503030833321) (lf 1117002666804314128) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544200348022960848916) (lf 1130481581190922252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523735087) (lf 1098992666072973332) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516157) (lf 7896125290236420390952) (lf 516157) (lf 516157)) (node (lf 761933) (lf 11812167736) (lf 761933) (lf 761933)) (node (lf 68727329415221) (lf 1153035864822644772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413531813) (lf 13087014928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 96766552817672) (lf 16443547845) (lf 16443547845)) (node (lf 9372063017957968232630) (lf 936857579513495608) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11611234443) (lf 16913031292) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 117661435084876) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 936825693675880460) (lf 1925227) (lf 1925227)) (lf 1157564759124410608))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 1144050653250650128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 1130494775464869902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 62129856946281) (lf 11811618838) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 9372026945722454507560) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 138004547862584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104933028069) (lf 1071947978161717286) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540203047) (lf 1080971124227833896) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 9150404814656219037748) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1062939679260966920) (lf 15638257863) (lf 15638257863)) (node (lf 16712130805) (lf 8560181070686570725444) (lf 16712130805) (lf 16712130805))) (node (node (lf 130304007577771) (lf 116561319559252) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449665551) (lf 139652339056726) (lf 7449665551) (lf 7449665551)) (node (lf 62129722662957) (lf 1107982274752593932) (lf 62129722662957) (lf 62129722662957)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3293511) (lf 4764917767) (lf 4764917767)) (node (lf 103366241173668) (lf 7822230227550390878248) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040009) (lf 138005084798996) (lf 2040009) (lf 2040009)) (node (lf 141303419363505) (lf 1107994367903711254) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704687637) (lf 3408249) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 9371765739143089799212) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885)) (node (lf 2023543) (lf 108863462883384) (lf 2023543) (lf 2023543))) (node (node (lf 8486285992611741450374) (lf 13087703092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1116991671688233012) (lf 14027399365) (lf 14027399365)) (node (lf 57731139051561) (lf 107756703383560) (lf 57731139051561) (lf 57731139051561)) (node (lf 2056427) (lf 9076734941847163109446) (lf 2056427) (lf 2056427))) (node (node (lf 8707709976289488486540) (lf 1144006672784883728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 954875277631717452) (lf 6510223377) (lf 6510223377)) (node (lf 139104396091621) (lf 78069083848718) (lf 139104396091621) (lf 139104396091621)) (lf 3195157))) (node (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 116559507521576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 138000521789476) (lf 1827027) (lf 1827027)) (node (lf 9445818464106941382832) (lf 936845490522816548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14899724430) (lf 3441023) (lf 14899724430) (lf 14899724430)) (node (lf 1728707) (lf 9371909854331165917228) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130534364192292972) (lf 7852597349) (lf 7852597349)) (node (lf 136905775538359) (lf 1062963873080770640) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 128104447402149) (lf 14228414548) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 963870382258569270) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 140750776483848) (lf 128108608430249) (lf 128108608430249)) (node (lf 14093884496544902529118) (lf 1153052362060709992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105015240155303) (lf 900819985864507408) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 137998238859272) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1107963581578018830) (lf 1957999) (lf 1957999)) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 131953275011240) (lf 112156629106704) (lf 131953275011240) (lf 131953275011240)) (node (lf 14832804037) (lf 96766419492876) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735783) (lf 891802890870751254) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112159649513604) (lf 3342691) (lf 112159649513604) (lf 112159649513604)) (node (lf 516147) (lf 9371864816135868874792) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 138002669371472) (lf 16980353229) (lf 16980353229)) (node (lf 66528306044981) (lf 1153056755543883812) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 125906229469349) (lf 774711497837576227) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839052807) (lf 8855337970971087274030) (lf 5839052807) (lf 5839052807)) (node (lf 7449944167) (lf 107756703088648) (lf 7449944167) (lf 7449944167)) (node (lf 2039929) (lf 1062963868517138488) (lf 2039929) (lf 2039929))) (node (node (lf 8633859947400709554314) (lf 17047249022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 138552156323916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 7305649320498383061004) (lf 15906726091) (lf 15906726091)) (lf 141304291852528))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 7527046293573482151976) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038151) (lf 1130533258372415502) (lf 14967038151) (lf 14967038151)) (node (lf 13577312605488510992464) (lf 135251742343190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1224988445433233416) (lf 3482023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094074925) (lf 783720899605282860) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 17181925432) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905641205941) (lf 7674737338654227218470) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120682653817520134) (lf 11543085091) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 891803990382395400) (lf 16040911015) (lf 16040911015)) (node (lf 141303956283625) (lf 8707800059272789360708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103915728511141) (lf 138549404860512) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879407054862) (lf 17046683744) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68726792233005) (lf 1107962482066391052) (lf 68726792233005) (lf 68726792233005)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319574692) (lf 100066832859176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761931) (lf 16845766678) (lf 761931) (lf 761931)) (node (lf 132507057856689) (lf 1107999865461932054) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252030384766599174) (lf 3187075) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1130531063778312272) (lf 1990887) (lf 1990887)) (node (lf 69827109511223) (lf 130853695766584) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31338833174565) (lf 12215148598) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 112162400469046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500509225) (lf 129749620293640) (lf 66527500509225) (lf 66527500509225)) (node (lf 14020088513050138345532) (lf 9076861042636729712710) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 25841409253391) (lf 1080958476085461008) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 9372062994310682837068) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 1107963581577740302) (lf 139104396091565) (lf 139104396091565)) (lf 3211543))) (node (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 135252682399922) (lf 136350717116456) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056403) (lf 140754334023716) (lf 2056403) (lf 2056403)) (node (lf 111830139851395719213236274) (lf 1044925280483213348) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 107214061027363) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 140754334613612) (lf 7315693637) (lf 7315693637)) (node (lf 136905775440087) (lf 140751448440912) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1044931881915957412) (lf 14362001475) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344237589254090412032012) (lf 1116992771199860790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 1098992666072973320) (lf 136904835899561) (lf 136904835899561)) (node (lf 115457101795695841518534718) (lf 9076897092324469669996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 96218744414351) (lf 1135007169977434128) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 137999849668616) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 8781587005880947834894) (lf 69826572574823) (lf 69826572574823)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p35960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0524e498ea612c438787889c871b0c35884f09c771d3436e87769c730b1c2df875e9c6b121c25b4e338ea2127435c87728ee3127c3b84e318ea21dbc3b886810a2213c2716c7c10f53002c3d487a69c4b12f43be8e1f9f1e22226edc2e307fd056e286830c80cb143c0bb858e80c713ec0884007817a012c026804f0092011c0ad8e4d1bb638ec71481f91bb2393c0318e531fc2390c003872500c9001e025815b009e011c0268e291c7601246ed81f91bb2393c08180631ca614fc0ab80bd1c9a3f84003852100cb395c3c08e5880c7012c0ad804f1c7602f4726806500c6390c70f901f1cb1387e38f804b009e011c0268e290092376c0fc8dd91c9e1c9c72a8e5906ae19b43d08e490eb21d8c728837b0b3218dc7f540638096056c0278047009a38a471d80491bb607e46ec8e4f0a3e02f4726800700c639623fac2df0f0d018e336821c800f012c0ad804f008e01347148e3b0092376c0fc8dd91c9e02f4726806300ca001c00081751c3e13ec2b388a30f521fd408881a10352086c3328e5082b702f4025804d008e0bcc0ad8e2b0a8a0cac226902a96e714f4718415b809a38e402580491baa056c079871f009a012c02390031c5a38945b987270e4a38cc71a84410a8240ba0adc04d1c72012c0248dd501e6056a80fc66d07e5056e0ad8b73808e0bcc141854108820caa0adc04702b601941798351064a113c5b94fe18cb218ba71cc0470a8a38c61a8902a9c5f19ac1a985929c4f11041944dd9820614e40bc8156898f1bc426385669063106c20f8482905f126c1d147b1845609f23d2d031105d1e360d0821a87ff1d4c3c643ef916e20c20adc263017a018c032804b009a013c0248047000e00043d883ef1c9a376c7248e3b1c5207e4081815b02a6134c26e851d0a8614e40ba8e571c9e387c72184fb0e4a159c45187a90fea04440d081a9206e39421f7c26300960134024804707de38f4715901f20150fbe17982630096013402480471bb2389c7118dd518ba0d2c19290352056134c29e85411c6238d41f78e2f0f4a02d407a800f00fe0ffa3d2c04d0096011c8018e2d00c601940ee87a50e4a38926ecc04b0092011c2a2900b1fc2376471c43ff86260ffc241503984a6095415d5037872219942f75035871e0fb2819c513072e0c321f7c3910cca0fba80ac8a1116b237c45a4fe1869640aa44bc51b00860c423d2c5270012001c27a86370b32159c45087a5112e22d426886e70c312136443884c8f63405413180bd0096013402780470f6239348058e2a8f634054131806300ca012c026804f008e3f8471d8e290206056c0a985430a7e14e40ba8e571ca6393c70f87b11c853f86131901500c60194025804d008e0bcc80590031c5a0d44712832520560fb4220851d06de38d43928fe0a06323843fa47b18e4a1ec2817c6810e31400e1a987fb8a6e40aa3d8c51f09f2001c00090030ace0244455811103ef1ec43fd41f183ee07c415d5015817a012c0268049202a407c71e502d85e60c9280fcddd03f238aa80ac06300ca012c026804f008e40541f9901f042a084c0468a3ca02b012c026804f0092405481683511c5140b60fc83511bb54056025804f202940ae1798326a03f38ec179901ea05314f42a28206a03b0bcc80e502784a6146434286d29f3314542f7475b8e961d6a433cf9910cd40962ce8628a04707e40c14dd983f23762810c75302b614fc2a1878ca03f38ec711901d8a8a0c9a80dc10302b5406634d87b311ca3e8280bc1950422082a80ac3511c75218e43188f31111404e0ca820a8f7b129c24683bb0f7a218a808c2f30655403e7f384bca01b0bcc2a2832aa017040c2a2815aa013115c5dd50078f222ef2802c78f1779400e28f8fe08fb31f6406c500191e6218a7ffc0d91ffb212c7fdc8b70fb13fae004800109fe0bf47f585c09163233c4584ff98d021b2a7fbc5e915c13fd633086630cb63bd27f9c2cd1fe31d443b84fef91c2211a7f6c54502b13fae45888cf109121d647988749fd31f4c44547b78f6e219a406c8e710191ef63de888909793f9e7c8888a9fcb127c1d24fe39042236c3f547878ea61e1a7f0c009000213e417e85671fbf211c47088a29fbb1a74161875c91e323c43204fdb9042236c4744fd9832a081a7ebc1950bce046c0e9459589a61c522c9c59309a616527eac4df09ca18a27e9c4d309aa18a27e8c1d105760424110824a9f9f1fbc4764fcd810616ac7de4fcb8a761c527e4c64311e323c447988b89f8f190445ec7b711793eb61628fac9f8b3e3c4714fc38e9a12bc30287768fd30b043f44fc1856a083a7dfc105020e0aea7dec19503ad3eee3a882cf0bd21dca7dcc55b0c853e863a58fa08fd31d2c24c869d0eb91f4e47387e88f731ee43e94fb7822e0b2c0e8481f91ce207a7dac2f505ee120a7d9c3f908313ec61fc84349f5f026c09081d89f5b12642dd875e9f5708ac7d4c19505960aea7d3c49901d93e960eb8fa3822e08727d0c4990eb93e7e28b83129037237c3fe463181060302317c62f09ba18c23ddc7bb10353e763d2889709a13e6e7cb877c9f3322fc47c4f9791f2205e45f8816902723cc4094f95823a060a7c9c6410ebe22ec7c8c8e711c93e3e47988f08fdf1ee43f74f8d811a03bc7c5c0c11f131fa447387cc9f0f0f54260c4a7097912fe260845b097d) (ReplayFast.packedGroup 6 0x39dc07d8537218e04fc05b87fd1b42237c3df807100623a2428690e9069e162c10b809c8fb309e43ec8e8c96970b2c12f48558d021c4a425c245082603623eccd331d1638845a58e7d008e42d41ad8457089a114c74490ef216a39f417580470a72381c06487d91d2a10bc13488548fb3381c73e90f72152212c74988b7048a104c3ec50f79c0e42a4749850308260bfa854c50b0d021b44365871904560b3412b4b4b9c4234cc74590a91cfa011c85a8b4b21df39bc871c16500e2412c8624b4b9cfa14e48478e931cee381c12e824521c61cf42278e95085e2d2a854c15d1c4234cc73e8047216a01c43e28887100643148548e6ea18b0994866427984f234ca7f6c1031fd9430e03a867d0de243bc4024e2785e20c4a33dc4d50c59132e46f87dc84f33a3473e90cb1c4e19ec265816504f1132e710867b1c4e431402580710f8a221c40184cb04f339bc73b853709e605e413c90e92185132e26584c321cf099409f439b85e201041cd50c3a1ee3a3a713ce272186439a87bc4ff1d11430e71390c31ced389e7458e771cfa42d433d84cb098643dc7138e6ea1ef013c03887c5110e200c87b813e8cf7432c33d50f98cbe087a03ac0fb00e9214642888df0f7e013c87950f784ca388287ac5990b85434e042800a8cf719ec873867b02ba39dc861835521c5430e29c810302ba055c8618e8aa193012c71050c58a6e0bcc864467b8cf6434c7454dd983f2376233dc04f0cf63a548628e6f1c4243861758271212a4334858d0b110ad431673b8e27a186376244cc04f00e119ee7138e770a6a431428482791cde013433d90b5009a01c233dc7c10f8e1f144708841110e226442c88030cf5211e42388e10f8201c21cdc39b062143560258070a18b4314713439987320e2c24150d18a1a4382864c03121a9431685a90d11cde01347478e7700e21f14862888704c64322868d0d11c4f3a2c179853506aa389a868c1030a6a42a486850f3a16a01c2878c6f509e109e60bc865f0b1909de13b8279057543be42088d2a1db238444c84d0a1d71d8c3d0415982060562466c8df119943a629b834f0a1a1642873ce6f02ca39f2871d0e30b25439603c80b4a1c719a474b505581f6013403ac52f20a901ce2ce85ee800301cc0008074a1c30d3c2c550df85d200c417f50dd8b3a18b2864c803219919ee29880fb027a077417585352192139433d84d10c1e3a44323862ca1b71a043b186caa18314bc8608e94a1b303ec09f81390a560774748864f0f0218ba86bc19d05754356744834f064d41268248846a1a714dc1798355064d43460ab8e772187430c0fc90cf9d220edc6f150cd81f614c409f50cb8e8a3a5a863c0fb04ca04fc86387fca18b14d429880fb05d61f043e387c5218a238442088870ca6226442c88031d2243242cc867b09a1432617580fb0a6204fc1908263084e1c62862c53101f60bac3e087c70f8a23844208887113221644018321027a109c0ee90c50e31431e46f87bf00e54316272867b0c5a13442cc8e90a18707ec6ec50c18e723a5a85fc239052542f60b88e7ca133426440250bb84ca1c9c122882d211142e6006801d0a2e108c18950b78f7e01c285ac02d1c0d42ce0e281b5057542c64438802a15f11e41ce50ad89ea159a855d01f114142a60bc8e76a14f091406c50a58e2a18942784a2f945e181451b50a38a4205c437882930cf6428611c86d0a03b017c80e509f8d02145c2784855a12a21540724f9f85e23e7a84ec04b01ca000c038509b84e2422284cc8411156158a84bc32d069a159c27c8e8890ab420442a50958a5a10bc1905093a0e2013c848c8a900e20a0e44387c485030a041578282a11f142c3a185909cab03e472a508981f64222846c0fb04ce059c09f90470ad1422e07d8165027a412c03850898a4a015409f508785e60c8a842c0fb0192099409f908381ca2004840c8b70fc141fe02e832684c3047412ec261055209727f6c05f1fd941f62208322a0f70d64286858aa0f311d423782df0f1141de37e87f48dab040401f81268d9f36c46d7863b1b6917d636a84d70d9d17c62fa84d50be141d63a58495012238e42df81af11d6203e45f880ea0e71a743508baaa0e3148c2b3506f831607b2836c51b025d41ae03c809ca0d31a04366506785b609ea832c40909053e6e0f6874d1f35044642088aa806b03e401a81a90221418e03c80a08e371d4c3a8879a8e2f1c5c26f871a9df33bdc77c86371de9418605a819700f2076247ec8fd107f0a94421883ea0bf23dc413c8db104d41760e981db032e027a82dc079013d4166200868ca07f40fc77a5057820a065c013505584ce04fa829c01b09e1414617580590641413e11582baa09b040c29f84f09d833b046b980591a853b06026804f1d81412e40d87bea09323843e0504790362282822c85111be1efa821c341066a301a820ccbb0482315a438c8db10e13e4e3a58f92a07f3bec3908efca07b13c43aa8687090540ee299858ca06f002c3f988df0f45239646b872c8f6723943d9902f911612ea46cc8e90e5a1ed63da88d88eb7122c3ad42fd85d20bf280fc8df10a13fae07c81109caf1d5472b4e5985d213e419d82fc9caf1a0c2414e55848213ec01c8112905b0a4c3fe88df1059394e363876e9ca30d8c244837e9c9f12cc07b40a5896a0b943c540a38146)) (q (ReplayFast.packedGroup 6 0x1f5642187d490d3224c4484861912621a2420c89310c11ebe42087ae906b210441a47c790821f1a3d6c8870f59215e44388568fc7221c3f1485f917e217a42dc8bf10b51f4645f87d09043236c410483991ce20e23d5c8e70f552176473885c907723cc41d482591e6209243ec8b711a1064e46781928f9323843e443fd91be0ff23d1c8df0f4519fe462867e89a3227c268487b913a1342436c89b09a111b6442846c907b2204236483b90f611b241cc87d08d90ff643683fc854b20f4152480990760a923d5c8390549064e404819280171eac00547a38f46002a3d6c7ad00151ebe3d7800a9d2314f48434e8f80b24332745c2f320fd3a26080906c9cfb1d5482c40358a0200d23b8c7510ee139560b68e549cef0bc4819415b85e2056a032c53900c91a363aa868c833f04140cf47858ea61e123c4c7530f111e2e3a9878a82af040c0ab4155820605521b6c2f506d904be080812e825b04040964129820204a2095c1010255054e0818152861f0bc4187431585e20c522d4c7570b511dbe3a8876e8edb1d443b6476b8ea21daa194c2f3065108de083823688170bdc20541278202049a3b9c7510ee539be1648fa086230bc4188430d85e20c326ecc05b1bb1392616f8e48814b1d4c0524e2180be402a44bc2f1112d381e24f8fba9bc70e4c1884d33856a0ac413e4279804e13840ab41db8f3e1ae43ce413f8a4a03ec13c813e83ab075415581da910718dc2b0487f88da0a9443f8882864b0bcc2138324955714f48154a898b3a17aa1cdc5130735234e10e8fa9043d22ae16d8faa90ff224c41e480590822012428c16710a121de29d90d28fcb411c2b247db82ce42ea263c46d10ee10d2216c1670e4a01d413cd0470acd000e13c8d33217a34cc86480028857150483e40e580be40aa001ce7d1a66381c0168003065a09e419f8e8906723a2c2638e21019210ac21384411d2a148413487db01ca1f943f18841110e234c41986f10cfa3a4c28b8e970e82428a215c003065a09e469983391d1639f4703833f1d12388443f82f10a920ca428e85410a8a3a541408e6f030609a44579085216a10ac216845514d2299424384b910df1054445885991ce21ba263c2f104f21c9c3928e931d2a42e4220854106510cae0188070800734cc13c80030656109c2208e951c4239f439282692186148426347e181f6079409e42ff85d20bfa195c32b219234ca195ce7d065643cc699432b9a66432419547c581f604fa195c7c5110e200c3e388411156000c17982791c421f844288e6f00be151419583291d2a148484b485181f61494873432b8656000a3f0c7c5110e200c3e3884111560bcc13c871f0e4e1c947498e951d2e150442c90d904c63a44844851f1cde017c194834d1d1213e42b286350c6e43ac74747dd859a0aea001ce8b1cfa1f747378e211a66013c8718265218a000c40088b70fc2037a3eecd33009e09e429182eb10a238843ee8e7d04f2378c74a8725085e2aac22b8a889bc71f7473e8d33009e39dc6f188410f8e43ca6f1c543020609e429188ab217e055c02d8de3076e3a4486c90ad0ad23a3c31a90dca1b309e438f87271d263a5c34090d38f021c4a3eecd33009e09e429182eb0fba214621388510641433e05b806e8fbb34cc02787dd21e542fe0fc81fb219d216613c871f0e4e1c643408e928fbb34cc73e8e2104f215240c1804f05d61f1c3e28841110e21644558833212a3a542a187dd20e213cc27b84f91d263a2439b868108461c643688263217d1f7613c8549030634cc02782eb1c421f1c4208859212a3a542a18e7d0e3e1c9c74986810e32098c3ee50d18a22436a3eecd33009e1efc46f87dd1c42381c865c0c901bd131e45588d3098d430e42087c70fca4272860c02d00e10cae2a082f3065542d673e82f304f2388443f83290a82151474a82810e4a09a4536487f84f2017c85c8e6f21763a4a195c05f065521de43b88db10fd42a602e9010a01b017c8064e8d9fbe41c2088c7c702221592712c1110f8d0c9e825806a86270bcc189432380aa421213cce8d219609e2189c32d064d09e67128e6f1cfa34cc0268e8d0646142c74982791d2a22bc703427984f23a34189853705e60cb483e43239cfa34cc1898e211c4a39bc1328165009a03ec746853705e609e419685910b1605f43298e910a5604fc40088b70fc20c8c21380e6a1070594026852f0e46430a712ce8d062614dc1798279065a017c1934da189523892457c2450e461f62416c7c10ffb238445743138626432c74647d982ca099c41680748faf013c06487a784e210bc84190cc862734cc74590a91cde3884746827906663a2428682f11cfa059485a805901f60bac19690c50ffe1ff447088df0f4e1f5c3df87d900d60c4c0208e071b42032486948cb900a1aa442088caa1533a3429c8279065a39dc0bc85910a1a3a241998d32906f23cc41b82a4a14f1f8445b87c28fb709a421187d91d261f6c33e87231082234c37847d9881a108c7038e930192429a13cce8d04f21f6402f8e6f00ba378c6998e21008e003400e80171cfa42a4860826502ca03ec29b813f0ffa200446f88b70f7e1f84038909d0062109c744834f064542a67378e7d02ca38841328e77215214bc2958e951d22194c8688e89006201c43e288871006436474b50d18a6e4342854c16504ca) (q (ReplayFast.packedGroup 6 0x3dd427c8d89009e020c7be851f200633ec03887bf203e0c841d883b5075620f2193c3271e09234602088d0907b0bfc17e848f07f20e0442f883ca06740cc7a54e9382ee43f26ecc24320f91f0e285873f0b150c9e8018f7d1b1244c43e18dd3005637640bc8f2d1da214ac8918e931c0a02dc0f2832702793a4e196912b1ebe0174749842721ce386a895c32d1b120cdc87f8f68a2473df48958dd8a22b141c17e507d8a0a044a6eccdd920f943fe33583f29bb3376474d90ff065a36243e18dd3005644c48018f7d017a01bc3e08fef206644bc7a550338a0e40ca6eccf7d1bb214dc7af83ab1ed20d7483e4dd98a1e37647b4866b0b1e376487fc35d1ed1376687f8f4b1b121f0c6e99003078a376287fd0ff0a1e1f0c6e990031efa362488a91231ed202f44e5912f869e0eac7af51238cd60d642c75115a1fe400c7be85370a723d7c76883ab1ed20d6488f50ff865a41f27fdc3690b5138be115827e9bb30e8405e837713991f0e6c491230f8600a401791151d351f0e7fd91230cd644c48018f7d1b121f0c768852b1bb21efc038832d21fe3d7c29b8e8b0b1e381428781e51d3644bc09e4dd99efa14ac796900322511f0e7968ffb224619ac89890031efa362429c8dd91c0a44cc03887c307de0edc7af83531c5e3fb4032858f0e3e098c74d850b0526090c7bf51338a720cb487f859300ca163c7af871f1d3613cc2858fed1efe098c12181130f4b1e9414951319b1201340248ed11bb238123fbc7f701b1448e7be81791da214ac6c4804d02f63a6c7968ffb0cd6400c891912f9b1200bc4018283223301c419683f2a1ff362487f833300823d2a7fdd0031efa36247b4911902f605e474d8f2d1da200bc295912f065a0cf47a580410a1a389c70d840d1cca0324120910f01b23fec400512f9efa4464895c1791da214ac6c4804d02f63a6c0178f2d200644aa3c6c78d021944b60ee8e38a2333da488c8ed11bb238147be83b71ebe0d5483e51199efa44641d78e04a2333df42958d89009a3cb48019119223e44847af834f1e9600c4895c0710f7e44a640d9123a21e3992890c3ab1ef9447e0988f2d1cca0a0488ec26514c144666c4832d067a0cdc7a58f5f00821434713912100ba111c74951178a1a3d2a825c52b009a02ec0f2806f209604f283ed07d1f05400e7be91171e0a44647ba800d1b1244746ec8e05076e400c7af5119a246362288bcf7d1b12445c6e9911f224a446474d832d02ba362467e8f2d02ca3c1476890fd00ca017c3358f5f066e3da288cd1191b1144866c490e91c5e3d2c19e8f68a23f362401591211ebe447c7028049016e01b43e087c9224a362405b807722523a6c0b08ed100be400e1d790031ed144a629b8d8900560574287812b0342025c1b791291e960ddc7b483530b1e19ac7825129869e0c4288fcd892252447c7ba512980ba05746c481691da23c140fc91278a8a055a890cd89076e381489091259eea448e0b88f2ca243362488fcf051bb24476768911b82ca3cb288bcd89222e3a6c88cc16b1e5943fe6c4832d066e0ccc87f51179e5a05746c481711e0a3dd488ac1c12205444e26587f2a22300ec1208112a21f015413287c4a21b1464096510b8e8a3e0a884c22b05b609fa883c4d3205544161658fbca207143c095510189f23d2a87fcf691e96143446850858a66421287ec5390a1e43ee0ac8157025a22ac09550f78a3604b2879c51b025543be0e0812aa1d7195c7c150e7864639923fbcffb0fed438e1c983f4a1c307f405a50db9e0a43660fe90e4a1a70cb41a683511e963da431d8fd6874f14940b4813c87430e8423983a69f431e047d050d18bc219ca746c4f91d1a3eb2866c2030a7e406a74bc2031d2d402e8058faca1930b7413f50c78e3a43162048689019d20264078808a18712ec41c888aa17f08ac12b50bd8a86055a85dc6f110fa229a85ac2331cf942c647a877ca14b067427850a386ea396284fc2df0575425e7ea871ca12b13d431e8560a12714f4808508d80aa214243bc6810e6621da845c4f70e4e159a7d6c0371f59422628182fea0fb1d1483e50858c9e162a841c5350e6a215283fc2b504f515ae23e839e8ad315ac26185689c771c9471d507d8cd2164a4e7c3cf139d41d638c871305ba41b625a80f6a0b30dac04050478f5a200a819c37705f940863a18424a0173f7c7eb4fdd9fae13e401d88a31fde0bfa7ebc4f90ac93eee8588e8e9f5b0ddc72c4fab8afe1cf43a1868d09e13e867ea88769f1b07ec74bc53f02ad3a567fd800a865315141944e938a6e0ca2729c48d0975394629d90a49c7714948464e39809a422a6f1c339212523ce0b290c691cf0b147c6442d8a4a10b23ecc04d0fb11e9e02c87a691c30b1c83a48df8206408246dc757090523461788de2919f099c84148af809a22ba462c2f1213d22fe02c90e0916f0bac84a489f80b24312031c0f900c522763a58e3891371d447294893895a38ea448c3c91ca11d863a58760821f03e4087411581f20452086c0f90219044e07c811286030ba4180414181f6050209cc0fb02710c861758320827b03ec09e413b81f604ea3bcc74d0ef11dfe3a6877e8ef71d343bd47778e9a1dda443c2111fad22163a58fac91031d2c7ee475d8e961d723afc74b0ebd1df63a6877c90871ccc868482b908620aa3f8c8430fe1) (ReplayFast.packedGroup 6 0x13260888d8909921e341968aab1ebe0ce419b8f751ed214cc287858f8ca2163a3c6c4c902221e347af853d15563816226901094d3104c84448f3801e01f481c812c8993012402e8f5f1b1213247ba83390f191f2628d835711a11e36088804909863b442988e651b1201341478f2d0502447c44f826511e6200c141807114d200c41eb8f4b06ae3da2264c1110092130c768805d1ebe3994006828f0a1e04b411c8f2d113e099440083ef05261c7c0d9903a851f0124088815d09860a3c76844c380b63a5a147d11b1b110396132828e812f00fc09540499c36362479680e51da205940168e050092434c26184c91ed202ec03587c10f7e40c440d813d1e0a07743c6821b0342025c0868e9a8f1b43ac08840979b12386c01680e51da23cb40b28e05009202ec03587c10f9206840e08dd300ee025c1b783771e96225c1d6834d1ebd132686984c90986386c6c48f2d01ca3b440b2802d01f6381402491171e0a1e340388e390f820774818821d043606840868e9b0382045c6e98077016e1ea406889ec821b0904086478d9e0a386c88b90d309e6362479680e51da205940168e0502220cb48718f750a6644642c787c10f7e05ec818881b1d36440412081dd0f19438e19684f309f213ec27b8f4b1d3643f47bf50d39c36362479680e51da205940168e050092438c7b4911721ce3dd4891806b00e202dc19f8dd321a63d2a891c0e51da2439c7ba8d891e5a381402487bf103621464288e64a1cf438c7b48f051c36445c6c48f2d01ca3b440b2802d1c0a44643e087bf2062206c87381dd220144666c48049223144060728ed11b12059470280492201445e08886591e09438e70d8d891e5a03947688165005a38140248111017601ac14188a921c618d478286531eea14941a08564a1c73c148718f751b12386c01680e51da23cb40b28e05009202ec03587bf10361f0481890e703ba440609c82651cc9439e10e821b02f606847f58e9aa1c7362470d802d01ca3b4479681651c0a012405d806b050622a43df881b0f8240c42928e5506820e9c3e28e9b1e0a159c0ee821d04360a2408b89eca1a70d5c87150cf8a36439a81ac6511ed1400e34282369f071f0c7c140e581ca3c127f0c727005a378a7bec51b00860c520d9c64f1f0503960888d8901ca06cc329912499fb16940cf41b3822207ec29f867b022207ec29f815d02ae00340aa815d1b12044467e8f2d02d63a6c095812d037e06cc11582bb05be18ba072c11103f603947ba81790ca60872193cd89065a0ccc88b858e81cb044429f8e051b123df4193832d067203947af43279b1201241938dd31fc23a6c01780709fc336240ba81c1007e04ac28d832b1e953df608881fb0a7e381467e8f7d1d3605d40ab8155001a017c7af83ad1ed219647f0862d05be13542d2812b025a06fc8274f7d8f8240c43fbcf2d087f395470d43b589ca1354368411182223992193c02b0092433a000c0070001044621f8d89076a374c0159003009601c43fb8e9b1b12012c21f83b51ba63df41938f750a3e400c3e082831fde22a481a8f69075604447d68f5f09e613dc7a58f7f0086434c2118e26a06b0a0c45487f71d36440431a9034a20310fc7be83271eea147c80185651fae13cc27b8f4b1efe0d5c87ec42321cf010c71350358f823fbc1938f7507e640d41ab9100a06b10fc6c483b51ba600ac87347f79b12012c21f83b51ba600ac7be83271eea147c80184fb02223da43fb85650c6a40d43e08fef21cf0fc41f9836f06ae0bf47a55035a00610fc6c483b51ba6012c01580708fef012c0159090822300ac28f80bd0c760444037443f864e3dd4732843f1d3613ec81a443f9b12399402583b51ba60cb41938f7506823da419c8f5f067e3d2c3fb802b200633f444b8383071e10ec035902d0f7e206c21f5035876a374c19683271eea36241a08f6906723d7c19f8f4b0fee00ac801804b00d636241938f75067e3d2c19c8f5f06823da419683b51ba600ac8018cfd0f821efc818881b022610fc81a90e708760e0c81584d309ba0c44007836ca1cf0e3c20f830d0a2e386c1238f7e887f0c9c7ba8f7d1b12017c02e843ea06b36241938f7506723d7c196902c887f3b448888e04887710fc21d84828fef362467e80b71c0a0174816903507da10fc21d838309050ed61938f75200636241da832d06820ce419f8f691ebe3d2c020839321fa225c18784f30a2e3a6c2068f7f005e386c732824701921fdc08943b59e0a36241da80491c0a0134768804720fb07e487243b5864e3dd41da8e9b09f6211c8018d8900e21f0481881131e5a090470d43b5908e400c6c483b51c0a012403883b51c0a41f478243b5807e040442383b51ebe0bcc1938f752006362403c805d004e031c89080710f7e206c26590e7084e038473251219b12012c73250e780ba362405a901103ba1514873507d9b12012401f83271eea3df43df8283103622a483e8ed1222307941d350fd869623421dac3b5008200fc7a58e9b1c36400c6c4804f21fa0a0c86050fd864e3dd427c90030ff2444479650e7874e3b421dacf7d076a0edc702507d9efa0c9c7ba851f200607040ba812b09e6146479685670e4e3dfa423cd89107b00b470d43b59b120ed40178e9b20d6070478243b580f20ed47a591211ed20e4c04f43b59b12013c8018847064e)))) (q (q (ReplayFast.packedGroup 6 0x96a8e2c5330c51470e211830ca38313942f94001805600028dfc04f064146f62ce904ca377144c1ab8391062146e60b58070a36f07dc26851b584ce293a036c04f017a01b28d9c50b0e86162a8d8c37b067e0bf28d7c44104fd46b62c3835e91371274166889aa357025407751a9828606128d3c5cd0bb213c28d2c3c909120254077834f2335468e0a38546a34312a43a6848d1071467e0cd820aa33b0bc417a839ca33712241c051998bae172c27851978d661b14278519589521fdc70f84ba9f37062c0568f9aa32712942548bb6a323137c26986d09f370b6430b8f9aa31f17741d2518d842a050c8338185056a193c103518b891a45ea3fbc2d70fed4626246917b230f3fa425d518587ae129c8c1c48d22f646067f484bca2ff12fc060917d8faa22520d8c069018906b60d8829b035945ee162808d01dd45e6172879ea2ef0fcc1d051759e7a35e41998f4e80e7192c0395173867a0cec6c351719e8e35bc1a08f48a2df0174221516d8a3204ba106c6fb09621e22104c20d0562082244ec489201e22728b5c5dd073945a60a18280a2cf188c8af51658e1e09fa8b1c8bb0c8545860a18d33040d457e171878aa2bb185c0f6515b8a860552470c18b11c1456602d8152a2af208412551559dba1d8c770515387be3d7a8a8c5150255453e0f68651077d453624a875ea2971d3436f822311fa1dea8a4c6870815236646c8e6e8253145409451478dfa1e228a2c13303cd450e151824aa2831b5c397513f8c0e1de289ec143040d44ee111828904951fde25487f6a273062c0d751378b7e12543b051359f1e425a899c495113944c63538e2887030d8c1c0512f8d761dba895c4af1ebd44a62d58772a24b053c83351238f5a21ea890c7070e1a447e2ed85cf09e142262569088a2371a3c7375097895e425a88cc2c30d4e1d727a5cf5f0c8211947a588baa22f130c140510b822e095a880c6070ef943f608b817ca1d708ac12d50e788f20e8a871c5131c4d436e0a4827a86fb18147af4327864e0df286cc36306f9434e2ad872e9c530b0c714875ca19b14fc0aa50cb9f1e1df26c4c1091b1142de11884038806033a850c1611d4921ce3f88872a12f18143be50898dba1dea322c55b0c8941ee16484990b561d7a82fc11704b140e645e8642a0671dec82f82729fb71a3c12d4f83826609ca7bfc363077d0a3e3038f5e837b06f415d823709ae0a3a7bac5df1fe13da643484b69ebf23c43be4f4b90ba0e02796c53b212d3c1629d87129da315048434e9b9cae1b42411c2c30d4e035c126882310421fbc47480f10ec2020c2d581d69ccb185c3be4e299fb6093270dcf911101374e3be8867077d362604181d49a7f124434d875c9a4f12bc41e4d258d3639ba67dc72d0f6a23da428c41d090510de18c8436908f12bc18c86ed07f210c2420c6ed0ef520f616b87f78dbe1dea3eec2bf091e02543d2c0d701e119463dd886a89971ed4474434f90be1fb2193c84111d90c4e28c8128851f13942f541b3828608120d3c50f0251068e0d181a700b2015c69241a7834634fc02a8d268347012c026804f1c5104466ec82430f49012679680490346211c08883132242069c299828f1b1201c43e090311bb23dfc7c181a703660442024c11100920c4c3c68f5f034e362419b8f690ca20fca0d1c11100920c4c3c68f5f034e14cc6c481a306660cdc7a58f690ca2442c83d41a3834e068c74d8f2d02220124189878d1ebe05dc768884722420a3c19387bf10360d3a189c1a706b60c4a264c53102790d4e36886cb04561f721a7c89f1cc90c4e0d381a30b0e16242c0832d022214cc14780491b123d2c0188f0503fa05ec7968e9b0a0e18b427283130f823fbc81882ff1bb2044c20690a11efd0c4e8908326834f068c6c481a71d360c4c026834e86273c140d38e9b06a63d7c7ba81110a7a012402e83131b12386c01683270f7e206c0d181751e5a214476843539b1220f41a9434f869e3b421a9cd891eea0ce419387bf1cca206c147804902220d4c131843f1da2227c796443f80b643321a9cd891eea0ce419387bf1cca132c8658e1a869f05d47824327851e01c46c441a79eea0a3c02480a7022217dc6c48cfb005e0c9c7af804f06720d3c02d8ed100e213ec01787c10f7e40c440d806302260e9c15f818b034d0d3e7ba83271ebe0d3c6e98d89051e0ce40178f2d00021f04818843e869f012486d8110864f04240d18049022201741938dd300f243640c0820301690c9e088853d009201741898d89005e0a3c19387f905060002193c7f71ee900060008070834f149402683a706a61f120d1c28f0092029c08885f71b1233ec2618ed1009a132474d802f064e40e402e908900de1f043df9031103642dc8728dd3069e3dd429284fb00c60e9c3e28113034e068c1a9c22305aa40d21a7c111009240e485b805d21ca374c1938d8909863b44026828f09923a6c017908900de1f047f7878d06a60d3c8198f68a16f044485b8048a11304440249089216f07f47825089a07242247b49117043a3c12844c04900ba04446c480bd21b6374a81cc3271b12132474d802f022201242618ed1009a0a3c85b8f5f022201242618ed10a620a3c8948f2ca06b1eac74bc81503d90c9e02481111b120cb43c68f5f06720c9c7ba478d80ba2aaa193c1110a66362419b9035064d) (ReplayFast.packedGroup 6 0x4b96313898513120b943a98fa9045e1894278812305961e0422b85e7832a2d9438c8e4f040607f496d81d30bce0fc296bc2e50ea63ea411684b5014a49f43d0873325124b3e07b92c781664b1a944c12104b93a9e17284b517722c543048ea7259e4a2490f87a125ca2c545b28a7b043a04cc7508eab04d2388a944c2e5096a2ee458a86091d4e4b3c5b2878123b214ec27292d725124b962c492d4a5132c5453d821d25114b6e7668e6104ca3c9a753cb6505ca12d4052927d0f421ce446f8ea725ab045c0c14ea7962a29ec10e81331d4d4a9e6f591591d41183e307845717764a9c570460f96822efc3078eb7a5b63ada75cd21b25aa055a75bc22b05963ad616f875324360aec90481971d5f016c05a460f9682183c5df482b9f0620ac47748f39f9e39ba307c457096a0b94307862325ca376a307c2e5096a2d949218a7b17760a2c4c38983162a04cc30792cf1d42195c75d460f815a0b9425a82cb034218d43a980a511be3a846f38eb70cc619b433486150c1e3ad47588eb309ea0f341d585c31d5e22b402e8f9d20c202d4348812311e63ae2979c80f0fd94bc60539208a5df0a8c0f352ed8fa60b2c96550d187d64342975c12120b54ba6365825aa5cf02d490452a1814e4a82972c213032a3f642a1924325454b8e347872ca5c3161c8d4c21523514b7e18183a0a5bb23b43f7920ca5b708ac17187531f514b6631180a4a5af113438c48df91be4b5602d9208a5a7045c12e52d189a619ea967c43f01ed4b2e96592cd856a3f6a965d26b03ad3e967d2825c8277206c09d52c9856a0aac85252c78162009a962c0b3028a083a961c2b525830aac12d52bf845e1a321abc3a506ae0e8a95dd2bb01494af635f825ca5771cec93e52b9845a009a95bc1fd01ed4ad60fe906ca567115c3d052b18a160972955c1fd25554abe35f8746a55b0b2c7d48fbf045e13c2955c2e320d94a9e16392a6a553217c93a52a7a4aa1fc44778d3f08a62e92952c2c7092a16fc3af88ed0fde46aa93bc70d24ed4a8e103929b0415067e1b4836b033d42967df90a505754a8611082b504e604c4107529f807e440a94ec03f20d54a6e02d8158a53311245d74181822e060294bd05309e2008c05a529585c6404a949c22f05752f5e9068bd6a523135c269871884bf492412f528f85763efc0cc84f0a51b1a1c278528b87e23bfa944c1331d594a1e2fb83fea50b0a8c0f4528380fa067a940d21f23b2029293fc5f724fb12d417283fea4f7189c2785279842a061293bc70709e149d61e68380a4e70244060527183323fea937c6fd01b21bf48b4526d8c46161c10a8672a4d7020c88c52698fa64832933c62521e149963128ffaa4c70b7415d5261842e045c92fd21704ad49760cc85a8a487161c92150ef807e43ba92dc14324b308ac90d523387d60c0c919514d8b72453292bc11f030d495624c917aa4a708548fb8670a4a317dc0f4524f910a12647e7917aa49b13c4380924b82a209f2924c2b503b1491e34a90eca48b07540ec819504391c0637b870109e1432611590c8a487085c91f52418faa21aa91fc117030d48f61658213024648b60ca81d2a3ef187431084f0851f0b641474da18e9a36828fac74123ed474e29291d2a34b0b148d240e582ca0392746c3351d19402e19d900aa2030b64880519b842648b27d8c4a51f61220e28f8882a31f13dc8fa516585be4592888c3c923353e6e2578f9aa0bf127c8c7474f8596417a086c039021919fe026911087fb0bbc1fe41938e9e19fa07ec0fd032548ee108923aa4330b148d5484185ae210290ac2cd243144661649214a0fb016c83e5115807a4452264c05909911246248911894d300ec5345137858e44da215c2f3085522de02b88b6839b14540e650f3808643ca194c05f06513a260218e88a4770b8c31381471fb1450e8a181aaa357125c8d5437d89520f541be5239829206027edcf911fb639ba91bc2cd0d8e096a91ac14320cd21062568840a4670e74918c47d084948be249917aa41b125c906522d828e18847ec522b85ba08ac90d920904fe080c37e92298f420292913c4a51ca5489631191178f2602927d1c22b059622ac7d1825684d73e3c3bc826b106d036625a82e507fe445c904407780ee00cc06c52238976488670f877a83670b6c0d9521f896a0b943c4521d86c6123c236521b85ba09ea90cc6bb0ed9485e15a82a9022e074a90ac49901dd484e0478b86a4230f8c060520f8bd21dc2906c08f01dd43c637c90f0a4170b9425a80a50f12187c878520985ca41b20e6c03f039a04ba903c389072e120a902c05f069a110419452038b321862900c02f23ff13ec6f143a7809a0e9a441c4f5110547f62a18158a3c314d48f051fb8b3a47e629e8628a3ef1d8c3cb51f58a421c842b347e58fca04f28f9c265027d47c635c876ea3df0e442f551ed84fe38828f5c03d0a0e3faa829c01d20a547a60a28204a3cf13e417e51e38696478a8f2d00f0ebd478e1c88896a3c31cf42c851db807e476a8efd19704b5475e02191d6a3bb115c1f951db8a2a073409551d98a7618b28ebc1c322a1470e28b91c2a3ab114c7be51d389ea05a42b251d18ac23f7c7d651cf89320b243af512780be449a74ac4990ebd036674a80d8a39b14c419147038e0609fa8e5c78f0edd4726355868ca3870d5c8e151c78d76)) (q (ReplayFast.packedGroup 6 0x2efc7e98e6705ae2d94115827d0a764c22733d0971d4a23d22f3d3811cce49640338213177226241658ed30ea6487c313933d09ae048c1ec92d70bcd3b4e5b28067042229ec1098bbf1da62eec14586df197e3ccc469853b045e1c52769c0670426084453d8bbd16ca2efc16b85f717723f541ec909711ea23e47c888bd2236190c2a4855d0e8e2e3422593429ccf4e040338213177202945df86051da63cbc92c8b6504ca399a9c0c06704261e843ce92d7930a262496b4fc78b563f1a96bc75304264b5a5bbcb7f0dba2dda984c8ab0eaa1d5c2785307832a1d4c99488ab260b4a6c904513585ae44d28acc3311ae1406e16b90969d4b0b249824ded85921264983474f91de1d822e2c5c51aa9183e4718f8f1081019e0338ded1bde183c0a582cb04564c0c3a78117130a26240c3930904fd183e58a8b6505aa019c6f68def022e04c42fe8bbf030e14e480d805b0c1d37be6f7815784562c54098815700b6482413f8bbf0dae3a7a0abc22b02ae150c13f4def962a29ec0aa91590a7202b46f74ded9bda49645b24ded80ce43f453d8b150266019c7568a7b02663a841458bbb1c4609a47558a7b1d421ce46c8cea502e234ea68bcd171b2202f46f6537185964dc26f7cd171bde37aa687cc01193205c465040b99a2e343c05c8d4c9bdf05c46f753098d02142c2784fb7822e0b2c12b849905920ad490b8fb70b564c229bfc57109e14df664c8c8102ca30029bdc49905920b2c3f388e32232446c3af808304b616ac15a81d6a6f340ec2c693778a6a0ffa9bac2711c6d4dce165825d04b6048495c4d1b9162170a68cc2d51175345668a8d1902da346a9b8c1230a1609629b7ccbf19ea05b463f536b997e33d40b88c14a66b150c02d81569c07130c9044d1d9a3a380c0b88df8a5bb04cc75d52878b1a40ec29a8786a3ff14d438a51b78816120a8b1d1191f1202fa7d1c2d921113d863dc88189d734374830410f80d22e32033cb1500ce043c115921b04fe04c436b85431d722efc74fc2d90ef1043e0338a7b162a2d9409982d5021e17f48ac8bbf0c1f393c5d786ed0ef1043e0338a7b162a2d9410e81330c1e043c5df8e7385aa1de43768e21889e2eba6c7cebb1a8a05ac739460f930a26245de82390eea183c5c680691a7a0a2c5dd87932669362e24c82c90b5617843b092dd17311de630b877891774d4c7cb8e648b2f020423c80f6821f2eec3cd828b1d75019e45d8179042e045c0ae82cb0b2e42fc5dc8b15177e181c3ce8bbd130e260c0d0823916ca38848b1810f1b162eec2278457175e2e3437680671d3e3dec8ff8f609b172c5416c936b1771165e10b87531f4617f2087cd871b1634e46bb8d8f09f614fc31585230dce043c2cb91b6a2c72c5416c81310dae1de63bc88f9102e4d4a461c6fd04f922ee92c821717722c5408b8bbd22c62eec45d8607030615242c488c291772efc25a91631776085c5dc8117177a08e49b78ea7171a4bfc1f388bb0306152439c92870c854dbe5df82171772045c5de8239014a17dc7538b8d25fe0f9c45d936d8c8615240c15163962a2d9416a821717722ef48b1936ba27e23d497fc2c925fd458e10b8117030615245df871f0f4202942fb8bb9177a08e475388c3971a0b2497f83e722c51f5632187d511854da6115827aa55b48f430e8621255a47da9b3d27704fd4ab63aa92aca6cb0abc12b536383a60aec3aa911ea6c31d54278535fa60613c4380814b04f94cf6171933ca6bb1bf490f535b895a44029acc2e11f5148f62ed923ca6af0b84311932925454d4e30b9352a6ab3e3c7324495892a0de43af5353815a07ba9a4c22b04d622ac3aa9348a6a31c3c1ff534f9d421b7c8ad8ee2a69b1aec16690ea8b93177c3ca92148b8b36e405b8df0898b172426285c4a27f1b7c89f534b83c21de29a4c22b11560b6c3ab924ca68f17347fd5345828e081a9a1c53b0e394926165924904ad4cce99980b71ac54d0608b821703a94cfe7c784af0ef54b5e95e82e325ae4cf6313862525594cee35d82cd04b54ce616f86fd04fd4cde35f811f04b94cd695e920a8cf714ec33d520b814a186c90541b187ba06c2999cdf922b23aea998c2db24360aec0ff92088ecb0b7c166822b243612d47df82bb04fe150c0cc8eb90e9e1d947da9196a65f3ed4718532d87b2239a95ac2e3256a0292995c11d04ad4ca61718627040e4c9e2a1927ca64b1d8c12d532185964c82991c549030917f617284b511bd06460c885fd03d94c860ec931f8ec6097298ec5391db54c6e311879101494c662ee8770a4bf045c10b82cb0bbe497a732c4af1cc944de4759136a62f0f4c0d8531588e211f41d2531385c2393a988c5850ce14c3e1168402a61b06ac084825ca617041c95c530981064c1e3af8fcf22314c167c887d3093244643af80830b564412873c46f21cd457e25a82e30f42457c90f862703fa393c38c52ff9f221f4c16584991fb64464737875f056a020c34792fea6071d5c0cc82ba84d70b2c09186bf04b107a613581e8a6031a3c12e52ff8b563e9297ec4b525c94af609192bca5f70f4c47352f9a4aa2b4297bc3391e394bd61e9831907754b9605380f683c30a8c0f082729d4f2d043078bbf1d4e4ace570922ba49e2ee275ac22d1f513a9e1658ea7045648ac75a4ea7977226144c483d91d4e4b5c97292b3243d) (q (ReplayFast.packedGroup 6 0x95c28c825aa1b70b7486d52638456498a60fc3cd24e5184e04885bf035903fe97d82cd01fe019c58a9347269e086c30982c5011a062c986825b183e1dcc2d581af10221fbc8bd8461263d307e0c5808d058a127c0518c1f263d4d3e16687910c260b14046818b261a096c110822b24be20dc3a68bbea697127c9a55347962a4bec16680ff11361db43b785ab093e4d1c309534b8bba1dca9a3c2c5011a062c8509343a5e606ba954d2a90fd907a616c881303d104de09b813522454cb616c8e64a6430b547c78825269620da98fc221045620dc16a8b64886b12ac8008875077e11a421a530d858a202c98640ffa5f603fc3098bb9162a1b1c5d28493015a4cb207fd2fb0d8e0b3407f879126322c5430982c5011a062c85087ed101e06bc2d58791059a3fc42429319173202b490b40ffa5f62c54309808d058a1b1c11c8bbf174a48bc05680fe8c27019c570460d801a41aa07fc2d90e9a062c3f387ed102620dc3e8880f03da079c07f80bf035e06ac309860d009a0584280802f02261fcc40d87c5044e261c7ce52fb80ce08e45de8b1515c2126492a87e710264c7c7538b8d015a4bea98fcae1162a062c8aec2d9015a45726e4c5bd1b914c261ba9114a60f126c1ce525f85aa0b645c15217879a239a850c2c5245e2f5a836c5430e293ede3f788fa9f1308ac8b24f618d1e23ca716ce2d00e123ce47992549a8704c40be474f8fe21d3a69ed283057534ae69e8d2b02da350a7a5c61f0f0d374e30d93469a5b12d47da48df8fa234ea3eac53326ed1d961e68d3a82af150c3a3406782ae045c033825c853716ac93a406782ae045c03382cb053617a43b28769832a08440e9476580ce1d44165829b241e34b40ab925f0f3e1d948bc84b511be2c545dc85e9022e49240419209014e0f643048183018215243ea429b80ce1b1c5d28493130a26240ab81170596497c5cc8bb9011e0a6c2d585d30ec61da48cb9009177e374c58a8211028e0b84735cfd91bdf14cc0bf4dd387c60b643038f4a85372e640ab806724be2ee46968bbb022e0b2c14d82569a7702b4060429b811e0f8c0ab822b242e2d941088b1505aa34ec906829b015a18240608f6103d934ee3f387ed1f1e1f4469d80c125e22efa696c157022e019c35d825c91bb3e2406248bb8c5e151a452c8a51cf242846a748a59a5a05a40b78e6a8ef312bc6e942d3916222920abcdef00ce1d4416987790456486c7d481568ef3019c6f782d314f61de41098bb900ce1d4475a8b65130a26247d4822f11ba381c9448b99258e023c1f18e4f175e3edc5dd828b0ab641b445d4fb780ce3edc3c78bbf108223e43e880c5255b01a4950c4571719237603387511f5208bc5dc819516ca262434786bb0d8e1b141298bbb174a0a2c2ad849311764cf425a878b07fe4c8436b80830e560f6446a88d711ba20943e987d101de030414b92a091772eec5b28bbf0f3e1b7c79991ff1e551de65b280671bde29ec165821d162a177c09982d50ef21db43c888ba8ef3019c6f7821d0b920b4c4c289890ef21e4490f84b50f1614ec30d91968ef32d9453d8bbb162a0b54099877885a70b74170821d0b922eec58a82d314f62d9409982e50ef32efc36f87789bdf37bc0338751115626144c48def00ce1d449848eb5032a4c7c5dd934325124b1c10582051c9e4ab49838baf0e2e1e7c5df86dd1e194d0e5b28a7b00ce37bc984931f17760a2c0ca80670ea20b2c7d4825303a61d8c772531f96ca26144c487511d6a065435d85c91c0e4a245dc8b99258e0f8c10582051c9e3ea4983853f175e08bc1f88bbf0e3a1bb477e530985c237ba92cc2b504a6074a804c751243e029425a853b265d37be804806714f62c546f7925916ca04cc750828b17761aec2e48e0717722e641f183f11d45402616e9008a38f02dc6a35009a012019c9849179055e0b2c8e3530994f62d9458a81330b921e445dd8bbf05164d3a804c2b12612019c88582af14f62c545b28bb902664c7c35d8bbb0ab60a2c76d90091d414c7e165825aa613019c165920f0bbe17240e981d70242027c53d8b1516ca2eec00b81330516054c750513fa63e074a7bec6371db534ee16a913e9a5b34b40b18d3a862b0c547be804103a14b5e27084e70c51456e29f862aa2170b2c36285e50ed9402629c858c9f6f1aec90a8f01838609726a8c155219a14e46a88edf02e23c02752c28b1dc903ce04780ea80cf019c17080f29ce70b2490640f380ce0b940794e67977e2eec3cd85e681e7019c15782cb221603cc5df806714f6399c5dd879b05ba2d948ad828b0dbe3cca733cb1501e604c45df806705ba39cc5b24de785923e9a45dc8bb177d03ce079811700ce0b2c9b240f3977e2c5403382d314f60b740798b65026602b43bc8dd59bce09a46ea4e219dca3ab40b28d548bcf1b7c7864067977a019c2f38e671c423edc9834e218bce26144c480671c4208ac0a8814311564d249848a7b0e36048c9b8936e9c432efc7338067177a2d942578e2117763a9447a883c9c434dec7c788411c41399e2f3806703f2482403385e703f2399c4558ed388f603da733c2130f3a2efc5dc821114f607ec5b2860507b23dbc79783f3051640222f3c067032a179c1028fd9130a262416580b30162399c3a9933d0246074c28893729ccf26244c280670bce3f649568bb9177a) (ReplayFast.packedGroup 6 0x354417081951dca32fc15d868520060044723910d1d0e3cbc75d919f16c93cbe7f681f903f637e678d8df9076e3cba8cfc27102c63ccc79587352143142c3664ea594f6019c75290a0a253020c1d050a180ce354458a92dd16c93a960aa84df09a63a926f5c0671dca35465b282871681078e0998287044637ac7508d5103c620da7f1cfe304993d7e00f801925cd3a963668dbf88aa1b4a5f9c6bd09e11d3e24c82c90e9e44625f6c1d703a600fc88640138042004c04f4b8388f20e7a5bbcbed16ee2e0a5f6cbeb17e61b8c5f64beb8dbe1bb45f54d9b96ca2efc9158bb8983f0234570429b840a16740d8c1470c51043e6d591c71bd503fe312927a80cf043c166875101fe0b847df89890362496c5b2829b183e366c130825b045a4b1c7278baf00ce48243cf406780ce2b84046810f059a1e3c5df884111ea1f4c406922f04ba2e940848e330b5606b26cdcbb900ce2b8407f82e1021e1aec363879f174a12d424983d925ca239a60fc0ff0362496c14d8bb916ca05744c482e1021e0b343a88fbf183e1dbc130825b08de08b49674c1f80ce2b84087889b174a48bc3f588710fda1f443f38875092602344c3898301fe0b8434786bb17760f6447380c5014e02a40558e4f175e12ac37183f90862105420c83190076034c716429b80ce2b8408782cd0eb22d9414d87951776366c9a58b99183e48626cdc10f0f2a2eec0338ae10eb21b1c5d2922f183f1f9c7c781f0853703fc0d8806715c2023408782cd11364c645d28b992142124c3f6885f183e0a6c3b64c1f859a4c645cc889b174a262417087511f7e1acc3628363079a49d41bf85ab05f6494c2c38b8c83e3401c6938bbe8363262407f82e1021e0b343a88fbf1b36019c0d8821f177229ec570808d01fe0b840878b6503e2307c3cf8bbb096a156c1458edb1b561f5494986c50b19307e5b28067043e2ee4570808d01fe0b8408782cd0d761e3c9498bbf05ae4ac41ec8605095e127c8948f5e83e32d9410f8a7b15c202340f88ea5177507c617082cd0d761dbc949849f256106c608782cd01fe467c0d8822b03e106c60338ae1021e1d645b281b10f2a401c3318bbb177e2f4436f82d7174a48bc99f87e683632d9453d806715c2023407f82e1021e0b3444d931925b22e6405190a1177e1fb43e881b1171a115c5dd828b0dbe36fc38b8e4f014e307a8cfc98901fe0b8408782cd0ea23efc8cf8d9b8456366c86b91dea33f29ec0338ae1011a262408782cd01fe2d94950879517760a2c6d59293233e00fc35986c5012e39d46a382b523ee05bc103931d25454a8653d806715c2023408782cd11364c645cc80a3214236ac3f6828b0fa22eec0d892a0a6cb02346dc52c1840a082c96b904ca5630fc45ee8daea2c70fc46e88bdd87b20f345ee4ed38e2e3cca733c023002a02726cdc15126d12f4616686c7093a1dca46ec49b24620e921d9c3d917a1043e5de83b301fe237416d822b1b36019c90d8ae1177648d413f81f9011a49544798a7b0dae03dc90487e70fda1a6c2518bbf1f1e1f445d2877708a6043c8b143b38e9603fc46e82db0456019c3818ae1175e48d413f84ab24aa126453d86d70dfa1f9c3f88bbf1cce11547c78ba50eee0fe41d9846c83e30b6c90d81f91da607c26a2c1671a894ab63f39254a4570b5c8955163818a0ebc05f48dd9b3603fc03388dd15c22ef48b18bbb249e23cc5dc869b042a2e9453d8453021d458e5de806715c223746cd80ff245608549568a7a9d4f143c95848dd91ba2eec5de806715c223cc04692550d361fb45d287d108a603141e98b8c91bb2ef40338ae101fe08e48b187751d4e2e349128bb907ce023446e9254a2c72d945de8bbf00ce2b8407f84af05ae0b84046925522c61f9c3f680a71f1e1f4472780c5175e0ebc960534f89ca137438c53478f3a3b925e8c3d317a14c7e28885eca62f150c38c41578ada055a2e6c6710cee17341f6530d820a040c103511b9dba39d40d48daa9ec3095c939812a9eb714542f64d9b81fe019c5708bbd011a49543f687f10fa223bc6cd822b2436050c53d8f5b177634945d28453262e2e327adcbbd00ce2b8492a80ff1b360b84115827f0dae486c0a18a7b0fe223bc3f38f8f0e061bf45d78bbf0956446c73380a704b60aac10585f70eed399e04692ad22c5366e0338ae1177a49543f888ef0fda203c24c808d058e03fc1708b651b362eec479924f1a4a1a3c5dc8ba508a609745c6810907a606ac4738189014e082c72786230e2e399a6cdcb6500ce2b845de92550fce3e3c07f82e11ec23d6c7278baf1b3617dc9159225177e0b5c25792c18dda1dfa6cdc0ff05c2366c960820a9eb7019c5708bbd0932029c47383d32541366e5b2849900ce2b840468985131203fc17082b5045a081c10580a7258e458c4738aaf04c20f646da8dab1b3629ec9518fed17720eac13481710ada150c7ad4f6180ce2b847b08bbca1af1d5c86b512b8c0a0f648955293955e467a8e5c75525252abe01f825c9487290c4798aaea1cb4394105519fa0d6027400b819b233e4396102853f02b1345e16686bb2395183630690e499fb01f467e40b98172345c05b80bb1b5d4bee24f87710ba240222cac6810b2a1b2a928c13124a1395e12d92731cae1b2a381c2dd0e0526a64d489ab004d025e939809704ad451e16f9146a4e7))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1c47c45b78c0a12bc1ec808d058a44ac84b85b711ea23e43e987d10f6e22f48bd80e9018a190c22f80d51bc60ee20d2c1a514f5179e65590f0834b07a40d280a326ca085404682c517722e6495491aa834b0694797849f0c4207a43bf93190bba0aac3b58e6705c24c6c7db8b651776179c5df4fb78d021c547e593449ccf366c24f85dd0ed6161465586ab0ce2187482692f89b370bc417a8e6720bd1dfe0d28f2f0c4207a43bf806711e32d045b292df17751dfe6558989130a1dfc5df80a524ce487a0d2c1e9042a3cbc24f862111e24ad47978bbb177e0234162806716822ee45b28d9b05120b5c80d84af0b5623d48a5876b101a207c0d2868f228523c60f48621256a23c2655c49f242d23c65df82150eff11542278bb916ca2ebc5d282d70dda12b4302922f0c8f3edc3bf462183d202344788cab22c6050c79792f905b6050c3a8921b22d2041c15482b5046606cc10380f50c3a1884997849d030a15f432383530ed9458e05192b0995723c4051808d03d208548b148f183d223c40468cab1b714be62c28184a5bb17dc10748f183d223c495a8bbe91e307a410a81431e5e486c8b482a90dae1dc42d58bb907b218144788fc29957050c96e81b3195641aa979c6050eed4b9624b9274a553125c2de92a8a42f178c8abc6b70ed51a7e16f93508d271a4c34f84d09f8b14dc2784bef8c122fba0f4c1e915c1350e3478fc4995700fc0be460d8c120efa0f4c1e9162908fe154827e83d3019c0f48b4083d71ae43b541e983d23cbc6558791014a186c30f85f7243e062c04682c5015a08fc16a8b650c1a350c154921b026207ac40a8e978fa6203407482410355350e4c28989263238c45cc8485242d18363c892090c1a370211fc18b047e3a5a655c18b24be08fc40a915d177d07a68ab81e916291ee63c7935c847f02343e9823f08c245ea0f4c18b011a0b140f4821b14f62ee46559209014e350c91780e9174a09040d588110f7203041f391df88a62e326a1c18b011a0b143f387ed10261f4440780c1035606bc31c81091a8607ba655cdab0c1a4822404c00d016907a603381e9168108f616e8e4e83d308f43cf8b15011a0afc0c5925f03d245ec22d8461047e23d45dc9101177d07a692f87e71f1e2ee45df86070e9a4d6c0f48837175e2d941108702847b2c5410d818b24be32ac92f818b011a0afc8bd80e908c23b94120823d101206aa655c08d19563b9415f91dea4bf0b645df5139a2724bcc8d546d1893a1b42583d25f160e0b5c597423f858a1f4c40687ab01d208fc0d5504780b2411c26452df85123b9296ec2b524693cbe7978bbca59f20548ae4ad18d122b42959c79326b93cbe0338b411e5e019c5a08c1f22321fc44778491238d3a961648ea4a55b08c49634cfd83fa086a100c20119f9477e3f387ed106e203c11dc2a3047606aa8afc469086144d606880d50f5d036637e80d8a26300fc287812ca1a3026c04c90b7004d43360858db90daa39ea859c4ad0efd3f16084824a83df07bc15081ea9bd71fa47e290889bcb0fac96f480782d637920dfc7f111de1fa20aaca7b02aa2ef20b9c45307e505565b2815502e6019c6a882d1100e084c8ab8223037e44c43d041bf8446019c16881bf038e0ab415482a72166084c15582bd17c23704743808f1bd63e9c1238f311cde2ee45cc90cd177e487c93286810d7a457a866d13511c537ae1118be10fe223bc3f491de8d7b26244c28b99174a43c418486bd11b9201e0aa81730556455c6f580671aa2088c5f088071057471c3d0480784462f849ab92ac83c704240ea4173977a055415e90cd02e6087432b915716ca019c6a8882a82e72d940338d5121a2019c6a891570f362c5409981e30fce201c4718172a19b43345b252939f4e3a1c92dc2471cdd43360aa82a700ce0b446f582ad055242cc6a88dc1219a4cca521c6530149055653d81551779208e160849301ae03b20aacb6500ce35440aa8a4310464a4c10f915724b6455c1118be1255b471c3cd529384261e84949879ca54f020c950d2f101814a4e0338d5122ae0b840ca875305760884898d1c717c3126406b913090470554521882317c24acc8ab925b8f263cbe5708d1917752f860338d5122ae1e6c79786a7177e2f847c792ad15c12f86420844f08aa2f82411c0671aa2065403384991682088c4118ba524b64d5c93dc4550f41496e22a879a979f0b2424c87d31f222f3a915c1090b56074a7e6ce731f9e453268cc69d11e5325e16484990fce238c5e7d1191f9a1d7a0aac1551779078e16a8c97254e029c0f1415594862d940aa821d0cae019c6a89157105720ac58a417389220b0c7d38e6f048e115c0b9845500d22f3a415c13305aa088c24c8d19177e1e4c93e8bbb0dae20ac440415596ca019c6a88155268e43462fe8ea1219b04cc58a415580ce354458a8133254e3a84053815502a643346a3810f0a72005c0068069013a027c8688b8c948729ec5de80671aa2290c0338b411e621a9c34e91df9776471e22a8ba4a1ef010c87b519f8fd620841244ea58fa63e447d382451cdd2b46008823694871a3c7528a431d4a1a3c033919f166a2b445c092f90586042c04687ed0fd6203c4108d512285467e7528bbd00ce354434791571e5f0b0c1118f2f15c1455e0338b409e5f042c92a91570fd53a967528a7b00ce) (ReplayFast.packedGroup 6 0x1df47ec8fd5046e004482d920f1c0e1cfc0c2477d8162019c17081950ea20aec5978fbf0422051c7f187690bd2174c2f283f117ba416c278836d0f9e000c020868b0efa1d9e3b38fb68efb0e9c7b88f471c32104c3b0c24716a5128e17087511f7e065415d8211028606cc1188fd91cca416c963920f0f2a4b5a03dc0a901c60b841088195131201ec7de81d102020464251919b0b0a447c3aa8bef05764b1c3448685202e19243a344a38152038c0ca82111f7a0b84251829b8536405a251c79d0152038c0ca821103a23ef40338fc7032a0b840808119258e2fbc3ce811b042237242ea8fd91e5e13c203dc0a901c623f44c487d700f6069608080130bc21da203dc211032a23f41708067160e42c480b82050bee19240a28769023604648fb875517de0aec013868b013201ec727845708aa128424184a3034a2d6459a8b53169a2d5464b8875108d06960d287e70fe23e3c477877d05ae1d82858c2e10422065405880b3208e046c08c8fe3004e417e7ec8bef23ed411e2c290398422061a7f1c0b301620b840ca811b0232027c0138bef1b912c1e2c282e1233608440ca8b068faf038c17080a904221e747e789890fad3f3e6568fbe8faf1e7407180a904221f5c7e3c3f117ba3bfa0dec2e120b60fc45ee8011023233ac0de87688faf1e7407182e1015208440ca8067110e1f5c80b82051faa46f40a3876902ee36fe07b84b30e3a36fa3ebc0e30152065404d888705c24b1c5f78dc90fad3ede07a84828faf038c17080a904223f64059879d00ce3cbc3ce844f20221c746df858907e60ecc6c18e191d9a3dcc7ac87d71cc13cbe2ba853b1b7f36fc3a347a785c2435c15d8629192a14ec29e8d0b19ba1e9c6394dc9832a051c10184f10baa3fea5f7c755046a0aea47ec2e1042206540a18fd913122fbc7de81d10b3a040408d88fc97df08440ca81b3016602c417081431fb2399482d888725f24b5c7ea8dc917dd399608c817c9b93138c274862897df009c118935e965f13ac0128236965b483c3b4876d0232400c00f809e960f2c1c88f81cd26c61a243428746960f161458382e1042206543b48671023604648fb809f0eaa007c15d90030d121d1a583c2e10422065444385e11f7a494c04d80990eaa0aec11a92c723d2009a47ec70122d120761b084828f9f1a1480192c10022416a368c7690eda3fc408d86850da11d865c0849116e916de140827f02920ad42db4621829606122dbd0d103ad11762fb826e834b0b042db40e78ec248ac12740e394f602a422e80e3165a2efc3a682cf160e019c58a8b4116ca2eec1608223051206943f3881d241a2e6490785e91c0e1e7c3478217049604240e9818911fa3992071cb1508ba2cbc38d879b0c421e7a002c0e7000a038a310d25f00ce2d045df82c10c422efc0338b4124be1f3c0548bbf00ce2d044c489871306497c16e82cf1f7e177c10b8e6511ea23e43e987d1102e02b4160915d0312063c0eb808321a203a406080bf008e2f5e06a80d107a638b2597cb15177e02a4596806716820b0492f82cf241e1882596c45d162a2efc0338b4117762ef43f4887911c62e947c78fa32531237e35c8e0691ab1f4c41146219732188490648b9a38e21e64118fcf0921202e22b83ec8f9f2e944118621a6aa1f9a2dbc82317ad11860338b4117722e64160808f241a0f8c46f87ec88bb2efc58a925f00ce2d0473288f50fa6208c8e342d385a6170a21ccb41175e3a9425690b0874f12748f8426f86c60f341df41e983d22fbc59741f181ae3f8a0f4c6170c0a2cb20d7c0b501ed06963a686df264102a60548ae0831b17743b540a994f607a41708621011a0b140d281dd1e5e019c5a08983130e2d940f8931b0f1e2ee45dd828907b216dc0c682a104da09bc1d3917b01d2117c22d845d01a203540d780a700a602a472787a9208e2ebc3ff8439027a21e42928601207106be1ec808d018249040d743a787b202343f687d125fa03020c6c2e10b6e0f640338b410446261c4c1808d058a0774413917b01d2117c22d846101a203540c687cb11720304062805301521ea43ff813d074e1804321418d82620b140ee9001106e06240c69047077237241dd45b787b2019c5a08289130e260c04682c50b6e0a8441380e901a203543e787cb1016235406080c50356029c05580a9048e393c3d48baf0f821b8c03885590e551f3e04683d9104e45ec22d845f058a03a40338b410512400497881af87b2023416280c1077e1f343e785f7101a1ed493e81ab035e1b5c12386370e5516de0338b410512088c0468827245e2e9447b85b7105123de13986e32531209e3f685b78fa24a820f8c067168218845b28223130e260c0f482e1011a0b140d281dd1e5e1d645df82d70b6e1e5410a8bbb05121b7c25781f1229623d447b88f9031206343e988270f6e45ec074827504e6117c06880d500aa04c43d48207040a1ffc2fb80a709920f0a2dbcb65177e0b5c0338b41034a2ee43cf871f0b6d3a5e3c091689ccf030474b87cc9b93029c96e4621834a07a4310877f85b64632310c1e9011a06947978bb907b237243bf86209b932ee424f876701460fc46e48b988eff0f64046920922d2029c38788e701822ebc22f845b09261f2c5d2900125ea477a310cbb907b21e7c5df8605095e050c90d916905521b5c39992f30ee6)) (q (ReplayFast.packedGroup 6 0x6441398ba501ae124c7d98baf0e1e09d693e84a3050109ce1b782630eb206842248baf0c120f6425581ef0c8619041e085510b8e3a3c40288b2836b019c5a08bbd01522a2410b887910560b0403d80a90342019c90f86d7036a06f458a81b722323e9c042808b01a22d9416a806384460b044c1898717761a743f488e311d2209441087b504e609d4125872b00aa40dc03141b78fe223bc3f48bba836b487c3a582c100ce2cb40c481b7033206d435e87ef16ca088c59782a48d7b21e4160920d0d792cbe16a8b14965b487c37a82e50ea60aec583cf5f046d2a260338b4100f602a410b867b0f421bf493e9209050205240a581751d7119ee03d80a9042e029490f935d0e0e19ec5de48fd86060fca33dc2c100ce21e45dd869d0fd223b43f78fa70cf63cc41208bb9174a3a74229817b171a15647bc467b8cf61b32423c8871b911f3e74b80e28f4f2cbc0ca9329014a487c312868909e208dc443811b003e004404f81d08efb174c8044767811e48423b0c0a5243e3c2c29d86810c5a1354366438b8936120c1c584248e9f1a845f2468d8b56075230ec7ed0fa21d922cbcfbf0576074c5978689023613c2251c1310bee07ba21cc2c91f9910260cc82b502364d9a03dc07b177d0ece3458407046d0c5616785e917da381a14dc5df17da1db203dc07b14f507361678083011e3ef42f48b98837b2d045dd828916c906c6119827c8233362c5de40e38422050c16d8fd8818f1024346407b81c602a41088195018e01ec16782a905c2019c0de81010396046c08c81cd0f360c544c481b103660a6c5b2431584223f640bb8670839b02a403d81bd0392046408080e30422065415482e1039a08140a289890b2e03dc0138477019d073605480e30422031c2c281cd0309069639d81a4839b038c054807b0552084406381bd020204642c281c90236072c101867313124b1c067840308ae11c423e83ed1c4e0e920dec0e30152031c03d82cf037a1e6c0e6821103aa061c32e81cf9aaa36e405e8efe839b019c15482cf246a1e6c10882ad039e2d944c4829b039a05f20d8c1b123ed0a6e16b879b05c2405c72785f70e2e2fac7998439177907360818211040640e407a86750b0e15f41f68dc901360e541c39065258d06f607180a9208e031a0d8d2c70812033a0d2c7410d19031e07180a900f60aa416780c7246a2d941088067268e2d041448bba818f038c054821100f60b3c15482e1032a031c08d92350362405c102814702ee3f540d241b181c602a403d82cf0552031c91a81b101c602a41088b650f3a06142c483f307664b6a0d8c1cb059e084410181770f3a3c1c7818f090c6e2ee2063c0a901c601ec167879d018e02a20d2c79d00ce36fa063c211030e16241f983b31dfd01ee07182e1015208440ca807b034a3ef40e8810102360464063919b0bbe1e6c18a8989223e1e9c5f78689258e23f2063c0a901c608440d28fbd00f61e7c06385e904223f1a063c0a901c6065410881a51f7a0b8414d80a901c6084403d879f032a06940e881190202031c4c4811b05c24b1c5f781b11fb239443b341b1823604041088dc91f8d069603d80e305c202a40ca8067034a1d4415d8fbf0362177c3b486d1023604640de8b2f039a405c8fb8685108d073608c811b05c208440ca8a88837b177c1708211032a050c0d982311fb2416c9638655093e46720d8c0e305c202a40ca81a50ea20aec03d821100ce1e7c90786d10ba617940e681bd03620b843a882bb20b60fc45ee87cf0082000c70c8f470ede3dc4209849d0ec106f6170821102863f646f78628834b020c03d80e305c202a410881950f3606f48cd81a5062a26243be9017040a1874251811b209a1e9c34488fc89470b840338211062a26248cd81950ed24d8c2d5911f0e9e1a2472784a28efb08440d2898905c206543be811b02322a267f1905f258d1df60338211034a0c544c4819505c2466c041876926c616ac88f85e10d161a2482d874f1cca061c2c3901d01ea110c251474f966a2dfc5c0869d0e9d0c56108819505c2466c0d98989062a046c08c92ad0f4d0c56170919b042206543b493630466447a0dec07b0f36038c17080a9042206547e783150efa1da414d876900ce08444c482e10f363f3c0ca81bd110e026c2ea92c717de372473584f08efb02a4071821100f61e6c1708fcf062a262408d877d202e3f5472888fd81ee12cc2518b648f4f0b8486b936105751df6054811901c6084403d879b05c23f3c18a8989032a3f8c9638fd917de3f2c3b3c0e305c202a41088fd902361e6c5b281850a66162c22684a397d63c3218ac2e10422050c7ec8fd3018e046404d8a890ed1031e170821102863f6496b8195036602cc058877d004e031c3d3407b81c60b840548211032a01ec3a882bb1f7e128c7de81d10bbe174c08c877d062a06c680b81b104090c5603382e1032a1d4415d8b2f0bca174c2ef85e91f7e084405892c706da0fc45ee8bef019a13c40a385751fb247ec29d8767074e3dcc7668e611eca3d6418a88bf06623d1a3bec2e1042206540a181b304623f6496b92c689470b843a88fbf032a0aec03384a3165e1df43ca8b068efb019c1708195094608443be9017040a051c47e85d30c5123f60ca82e10ea20aec5968741108f1dcc3ebc46f01ed1df625182e1032a1d4415d821100ce) (q (ReplayFast.packedGroup 6 0x71e2a0903c8233062c15f87aa8153185c137407b859e483a031ca7b0232018c054807b038e1f3c0339005037a1d4c17181c5032a08445a08989177a401c5dd82c1059e07345dc83d9057608840e481df1732125c90687ed0fd6217c41092750b561da4084824b0d1e1a843b9849d1749077e1678e07110e1a1407f41c9832a1d4c17182bb042249f494a8fd90d1202c4423823707e2004404f8dba838f01ec08c806301521d6491d821105c606543a98067168226244c28767058621e45cc8ba508aa1e845dd86230efe374c2f087e90d3a49f494a8b65037a165c47488ed04460aa441087ef0806092c88c92c70212020c1274135859e1aac3b7411980ce02a403d8063023204d20e2cfbf059e26fa0c7c2cf057504d690f821105c606543a98989130a2ef416782bb0f4e4d7412686d0823302a403d806325b22ee40338b4104220f6443c8ba502e63bfa031c06314f5039e03f8826817f496c7d3406380ce2d040e2806700c601ec3c980a901ce0aa415382bd059e071c0de8217162a260c4c38bbd16ca2eec3a5849910f2088c16a869d11022e9408c88e311d223ac4768825106e20843e887ef11ee063c0ef824b026a02fc0f141c7a1b6486c13f8103042e26245de81ed224221e41398ba5023643440ea41c581ce018c05482cf0f4222e45de406380ce018c5a040e987e63bfa05fc2bd01064a9c0748bd7017d06de08d81d480c702a403d80e700c60af458a81b71732023c30e41b7859e23940db8067059e23944c4898511e2482c2c2811b030d06de2fe82cf177a0a9c25a878b0f12019c0db8bbb0d3a1d820dbc2cf0a76019c0db90dd0dea2ee45de89851312075408d90f106d20f644138ba50da61a9c22b83f31df506de0e4817c80c7019c5a080e70152085c1678063177a2ee421c8b9880c7039c05481c7038a085c03d84b5054e1e2436b82cf057a06840338b15177a19ec24c8b6504460b544158bbb037a1a740db8e2901de034406a808500c520ae5dc8bbd096a1e2c3c4820d0dea2ebc8ec83d909aa0da44138ba50da61a9c22b8b8d1da20fcc18c8f54904f126c1d288fd07451df608d817e88cf15f49bf41918d3a2362073c06716820b040738b99241a023c0c8807b0152119c3b3900717720f8c413476780ce2d04160920d0fe223bc21c87e917721e4c5dd446780ce2d040f682c1173248343f687d10fce023c58a8767015a487c052853b0bee2d9416a80671682088c17290010ea648445dc861b0bbe165c137818908ce20da3b3d21f162a2d9416a8b4104460b943a98bbd0e9620dc0c482bb0d122c1a204c5150bd507b60338b4105822e6490687f111de1f9c8008b1508c207b43c98bbb0fd2401a0f6c0ad014a39242fb8baf095609ba073c0671682064403d80a903da2d9411180e7241e381c3c7868f037a16dc2048ba48b6f0b044594409a41e1e3c03381bd16ca17f42048ea126ea3b8a204ce070d62019c907878f037a1e445dc868f096a0b944c289890f021df438c87d522aa3df476f40e7962a02b40338b4103da2d941118b1505aa2ef407384090b6e471c0de45b7977a12643a58b1516ca0b540338b4104460b9416087530b6e1e4c5dd869d1102238c47488ed106e20843f7818924d63f422dbc06716822c545b282d5177a088c41580e789321d2c16086a71046035c3f387eb0fe220dc41088ef0312039a204c1ed014a17dc5de874b162a2d9416a80671682088c17282c10ea640d40c48b2d05762eec34e8df10ece3c2a0f6c40905ca26144c4806716822c54703868f0b6e2e9441180d709261f9c3f5881310e207b47d9870f175d16de70385e9241e1b0c13985b68813019c5a08bbd11ca21e45d28455177a1264172898513121e845dd85e1110223b43f791190106075420481d691cb2ef40338b4126ba2eec34e876100ce2d045de935d17761a7490f80a5130a262408c861b24ee046c2be81d5013248e497348b383e2208a3bece070bd21e0438592711c851cb6301854b0c85064603381911681187630e920c8d7b1b8c396446b80fe0db213ad11301c109362e985e524ed07b690480a704e906d617287531f7e1df47f8419180f6482405381b501520b04126920d1732381c4118ba500f60b943a9806703222c5410b8bb916ca088c90487670576062416a86bd24fa11242fb8baf03da20543d583d9095611ac8a74767a0061cae00f801901691af60da807b01520b04126920d1732483c3c781911c0e208c5d286d700ce2eec0de868f16ca088c35e81090496207c47246bd85ca17f410b84b50306114c3ea87c2849f0c2c022424d80f64bc43f687d10152085c5dc824d0ece2e62126c1b500f602a458a8217177206445b282c10446093c3c78bbb00ce06f43f587b510421fb43e887e7104a204c16a8987130617a4703868f049a092c06880d501ae04245d288f7026a1af493e85f703da06240c781d90f52020c95387c1017e0f9c03846bd9776128e36b872c849f1fb43e8920f1732023c3b241918152085c5dc8989162a0b0403d81b508c217a4703868f2412128c5d2882301ae124c3f58191104221c414f8fb3049e2ebc08491650e1e0ad4140907d03b1128e9048e070bd2483c17287531f7e1b0c1398281029205d483042738f0249c493b4191a412029c703868f0f722eec3f387ed0fd6204c80088bd10e2) (ReplayFast.packedGroup 6 0x1d5423d847f21b613c4179844312d21d0c3a2858912c6268c6208cdd12ca0ccc6318caf199610bc467496598062fec133842f12c925a60c2847b08fe0bcc22182b7056609ec4b58963134625a4620cc1319b60ccc66649698ea625a4133827118c1268e5ff8c87066632124b5c2f3056e0acc13d815d065a161c45f89a1192a11ec23f82f308861d4c685826712d325ac4b286dd12d126863a887530f2d22fe6418c61196222fc65e496388f611fc1798443056e0acc13d875312c626844d186ed197a324c1328c7096f71d543a985350e7a1c52599cc590fb6341a465d0d1119631746438c45192209a421782451665232e392826716f631bc6208c6509ee091433e88cb1d1d2dee392908d100221f45bd842f19b21f6c6264b7b84ce1d441918b7b16661bc434b8c56a25732fc3928d0aa24314f465251138e7633d286dc7570eaa0404178851b09e143462918525190d43366698cc50666302a865c4f909ee332a518c3df0b723baa510d0cb146216fc51050cb8b7a16ec51250b189f20cc483850a78a4a159a84fc73520d115ae24d856b08491f9629287e4a123181c6d04e53858e16ec7754b7f8ea64cf2282c2db16fd04564348e52807300e42828114a0cb00c40b8852321223f5a7d4c2cb1f524c0c3164d8f9b1e05940af8d38a0bf070494f50518a624142823c03d022940f615382a920730ca413d503782be3502736c4a91cd9405e0018f7104863c9a12fc2cb022e097a804c499096e3f9c7374fe38ab60a2c3984fd18d7639d27e7c3d50c0a3e1c7e6c6411f8f22f44474fb78bba3eaa2f3c78f03d6487c2e885e68f0f0b8c3c34fb58a6e421a7d5c79503d53e9e2e88ffa9f2f178c36187729f07129425d47cf858203b23d3c7cf0f4d3df616c8d2a9cfb39f419f83391dcd03ce24b80f29ed30b849624f5f8cc247d2797c16f24011d861678760846b067493240c7846a031a789c02f00053c2616b914a9e0f15d47d54eeb8916479275cc2d7160539ae2548e6b09753ace16280ee9d5b0a9c13f4bdd858a2f7213cc10304f13a8e7748d4d06663bba74ec42304b53a5e96681d69d2b005c006809c9cff15142784d579aae0cc46ac4e7d9dd60ccc7784d4f9e260ccc78c41a5845e06925aacb55061d35266a78d490662352a73ac2cd0ee539c67b488fa9cdb488425e4e6ba1962222706c1011c19372616581d325d6075a5f5c2b504564a8a5eec2c915cd21461178850942f285c5f58dc917b9285e50b8a1b232a27da732c5df17a1395e24688e69c530bdc27584e10e2a110a706c10503a5380e28a85f297bb289c1ed8a1a880f101c5ee4df5a14e03826f8c7ef243137be44b830d0a2e09726f0cd4d02ca3a8a6e4c3db232a27e26dfc50b0a1e09625f5cbeb142d36ee24584871755364636f86ed1765362e5d0808f142535467f3875c96ab010c5aa4d3585964962697c2cd232e1dca695c4a9244534565f98e56992f127c1ce4bf3845a2fca60fc4d723812fce15b822f236d2fbe080810303052e7e0808b9e97d70f6c5114be5823a01125eec22d019d273690c89cc97b72c3c90689e490a31ad473e44218842214246cc2cb251d22e646c88b897af2e7490c8ae4973f040c0be4b818a221b2a289c513061906c616f870703612dfe93b83fe96b31d4c115909e900f201c5bf8b5902c605bc6954b7f900e05c40b38d2a96b334bc0b48e6c900f2d64403815f02d634aa5acce7f1ce2059469a4b558596010412f4b538a3e15925a6cb4d1b223a825a6cb4d1a9e059c6a34b4d82d2059476d4b3580b64da2597c48b09122e7a596cfbf25720aea1a3c55f068d2c1e26f84d30d952b462af873095133e44899498385aa3e0a47ec48b0912121c5ed48f784b61a04478d27325d123ae43484be91cb129421848d995020b1c51d48b994fe29dc69f8a808d5b1ab45f9459785ca165a0f5c49d03d522ce04a85bd2271221e24e8e430edd211e06b919f10451a3616487d31f22446474a80830d191e9635085b68ecf189c38c474f8a321b320e6c1cd0e9e2d620e6c69d039907162788015025d05ce6a88a7a82ab1cac1d3406380c605743b38173014a0b940aa8e0303890726886812d0a2a1db20e2cead1dca05740af81671cf6221c781415582e6029490f853b05ca018c0ae876700ce07243a9935d1aa24c140aa8759059e1d840e287a50c3b3a8430e8e7482ab05cc9ae81549013003c404415580c605740aa47a5908e1e9487848878a1e4a1a423c4d526062b44096482b9f6a4a3424148079d6605846ae47cf9a2a05c440347a79bc237d40b78d148f4b0054096476782e6018c0ae92b504391d862f286b70ed91b4696391d88cf7090c1208e0c8c3b05846a345978ea63efc97d4461823a05f21d3c689046d02a625780ad015109ce16082728627042c53d427389261e92127c13305164a147c1424d85f63d1a0f6cf9703dd078e360825a82e72efc0338b41039205cc03d81e307e207b20f1cbb900c60a340f18bba82e7018c0b9828d177a22e45dd417397722ef41ec88791e4e05cc5d241ed97ba3c9a0f1c1c900f62e641f182cf074e2e94160920d011e1fb43f887d10182029c0f1874d05c2393c5d784ad07f248720f1c4611629077e18981290daa3a2446e41c980ce07245a041cd8d362d4a0e4c1c900ce018c10f8ae1183e43320e4c15d00c5)))) (q (q (ReplayFast.packedGroup 6 0x32d40268525027e32f41928043195e1f2427c87550ea63f5c2b386350e3e25a47e581c5196d1f2645482830655010e601817b196a0c940ae8757090211ec23a810105e2146c86d81c70a7632c465c804311520a0c1d5800119661f246114043a1b614ec65c847b02020bc423a87570902146c0e38cb10086300c0bd8cb5064a14940ae87550ea2229c65d87db022e070c3a78cb70e3e42b2453c52509ee0eac2b28cb30c6e46ec65b47db9d120ab43a882b70e6e108c47b4325867e0ce46578cb10a82436a09fc0051806320c0268c610b1205ec65a815d055a0adc84d8803050604fc192832d067e32bc74486ff9d3a433a192d0c1189104fe2c4817b000a32d4641815d18c2426c40d88a10ffe3fbc2928c03042e070c0e08cb7184604fc6578325065a0ce48678cb108462c1465d8cb90e4225aa192c4f51906318484d881b11421b5c29288bf0aca2c140e2c637197104fe01584f5236104be1bd82fc800b16240bd815d0eae1d54080813f0dae1bfc0e28c8b18d20134133852f20aa2004401908105061f6c662803100e20cb4866833d05e6337c4538239064604bc08d800509e104be8b6812f19e2134c4678427210d0c8e0068c51064a0c8a453c7510ea61f6438f8cf50cda1e623edc15d02f6322c82a88030506200484082670dae1d543a8851b21b6001474482390fb21c7c3918cf10527108c365400582f6322c026815d0ea6085c0e08211185600ac000806b065a02dc61e88bb00ba40b42138004838b162409f86ff056e0acc13d8725038a0a4c4b487db18ba323413484f50c6e2c2c5c2832d067e321422a90ce8fb70a4c4b487250a421bfc0ae804d20aa200c40d8283114225ac3ec82390fb60cac66347db92d2057474481c1185a0004196834107e63382149c7250a421bfc0ae8635042e0a4c2b4856306820cfc19c84f507de1f6c661866d199d1f6e4658e8887df32246428c8723c63232149c7251142229c454881b07de0a0c82a8c5d009609a4149832b04723a2464241c5827e162437f82b7056609ec0ae87db042e0714584cc8f0cae32520e2cb090e4a148402690551c76206c196833f067222842b184f3038a232e11c87d8838b1d5c3aa810111963a240e2853d19911f6e5848969166613d463587db19192cce39285210ac6228440d8b0b20aa2ccc6474b0b8e4a2c2c5b8c04d08592c2e62e8269170a115c5b84b098e4a148431a89691612323462e8c8f09ea2ccc2b388a1203e22dc5854b3386722c2e5828c86961318d44b487250a42013403a881b11421f6c6368c6b215a0ce45828c6492d31d5c3a889688fb7013403a881b1142200c14187250a421f6411c87db085a01c400090ad09e600a409781c3038230b23edc7250fb208e4026807510060a0c195832d0672232c5828cc9219e108c62a87db1a012c163ab875323f1232e36b847b08fe110c66090cf081a108c46546ff82f6302c5ff8bfb0a4a1c9437f8b091346303c29e8c07085e2c12584c15d2136206c45080550e4a149471d8563065a13e427b8c051822108c86749a38eae1d4431a8637181a25a60e18f5a8dff057484d881b114214943ab87550ea6040486d8c0509f242c42b18c070c6a0bcc2788515181a18dc3148c0e827f16240bd82b7056609ec0ae87550ea604fc37f829518251bfe3aa87530dfe324c14ac54105291bfe02688570a8233cc638908d10060a0c1958ccd0dfe0cb4867842316650cae19f832a90af013417987570eaa1d4c08090db09e213cc28c885712d20a546388d070e4e47ca4b4c7550ea625a242bc7550ea6215c4b4c29519e5215e3aa8753067e333414ac4410e3904fe2c4817b056e0acc13d815d0eaa1d4c14a90db027e31044d190cd0e3a43442138b0503470ce419f8cc0827f068c3aa87531612215c6058bff18263014132871509f21c7c09f4857961225a442b4b098eaa1d4c6348c7118ca318c868871d0e2a109c38f8321215642c24b4c26512d2227c8468cd292d31d543a9880110064204141909d00e2109c018871d1999215e3aa87531916321c6498c850e2a13e4018871f1bc50a560d1858902f60adc159827b02ba1d4c28e829519162ffc6438c930672215c3df8283203e22a4190908b084e324439b871690af0ce4038802d18890a560d1858902f6057414a853b19e6304c6388cdb0672423440182830dff01c40168c58852b14740d1858902f60adc159827b02ba1d4c2a3829504ca2fec6348c6518da0ce41db8c350dfe1c5c4b488a11152206c14184c907561824633885718c6010c0008c1b00f207041c980a090af0ce483246ff98ca0ce4269851d0eaa1d4421386ff0642214c42b8fef1152422c63786cb0846103463184f921bd0a5628e817b02ba1f144018857052a109c5848c6506463132584c15d06422c1419c8c6906463142582c15d17f60c8c5fc496b89ea18dc2b1429582ba14743e2880107de0a524b4cbfb18d20ce48458c730e6631ba14ac7530e2e1c7c14a4589856e0acc13d815d08f611fc0c28b7b0b1214742ba85710a6614dc22189691342342a4b4c2b3056e09ec64c8c9d05720acc103875312d231746478269085e25ac5be860716f125a64b48c5e92d72c2458286dd161525a61338753085e2df45bc83230c0a31524b2ccdd12c7333c1998c148b13040415b82b304f606142878b7b0eae) (ReplayFast.packedGroup 6 0xcdc1998cc28fb330241978c0480130cb40f188970012146c6038cc1067a334437fc55319b9163e299858e8cbb0e74002848108ea22fc82f83a483c7146c004832d03c6433c1ce89650aa71d443a98552873b00142408475073e476c1ce45538e8a199c3cb41e38a360cb400282ad056e078c2c9855322623a7428d8005065a078c2c9855323b600242408475073a199c4b24553800a120423a855321e60e7c32e83a483c7146c002847508fe078c87b902083c70ab415b81e28aa70ae424082ad08ea17841d1866b03ad146e28d8009065a001415682b7219a1bfc87b451b80120cb400281a321ee433c2a981a38346301c1988c04899b410c604833919a1002600487d917f60cb41a084cd0d520b4c0b881690a364074642451b8202146c6268c828d530fbc867800521ee154e15682b71d390fbe38f87550ea60fbc5c28ccc87df1c94657434b9642017c5b942d385e60c5c0028757090211ec23a81010aa643cc28d90f721b6225c86781a1189a071c11c851d0a7a0dbc20682d30696340c2118d010cfa1aa4463881b213631b21a5d0db0a3a040428d8c4d062e00141f7856312d618d462e91d7069632da1f7c89706de001487981a1114622843fe881b07de166431b85c287df00141f78ce123ae327a1f7c47b05e6040423a87570902146c0e391e30092426c63542d387de323c2cc863705a625aa2a9c0051986154c66588c9190a3fb402f832904c62aac21384411992333428f88bb0cfa42ea464c1310a4a01345908cc91176228440d87c504c60a546318271199922ee4b58557998e22fc64d455385e60c5c0028757090211ec1598475056e040428c8c4d038e22ec13e8caf190a099c5368741199d13365fd8317065a1d4c27a84cd1986133e8658cc71ebe333a266d0cf08462de2004cbfb119e0cb40028c0b180a43cc87b8897219e00242ab84f509ee154c2aa8c0d182217843608ab280132fec60290db0a7a303c23d82f3020211d43ab84810a36071c609832d219e103444b836f000a43dc11c90f30342233c6058f5b099a133c0048c090c76108c60887210d52232445885c3192500267ad8bfb180a436c29e8c0f08f60bcc08084750eae120428d81c7182631345ff832d0a3a001487988cf18160ae4156875323c6234462281d7115a1ff44d1881b1146336400487c50ac61b7c49d4f5b82022fec602851b189a2ffc86d853d181e11ec17984750eae12040e38c13119e302c07d832d219e103486d851d000a43dc11c842318221c8433e86a9118e3e742cc8c93981a475c6004c45a1b614f4607889706de001487981a10a36233c60582b9055a478c46881d7181a268c87a4bfb8fb20cfc0808c45189a0cec5ff87550eae0bcc278853d181e11ec23a8481038e304c604800505660adc5fd828504e230044d18c9319b3059c6014c9394d631963368c14988b1f6419d833f065a3024402c5190a2a134c27c82e905660adc7459107008e017c5fd8bff181a30445fb85251642303c2cc81e50282304c13d8294828303ec33e827109a220140a047d9919e1f6460548cf8202143c4674c358cda33d2590c7570ea614f459086590c511f661968323996a00143aa82b30ea21d4c15b8c69064a322c13d816504ca29c414a8cf30a5e0c8c3ec871f0e461b746788a670a32112436547d982ca1d440028a6f14da1f6422a823914ca44343538cf0852b1d543a98294864b3fb48d78328800b0014192832d203a33623e4c65519b90c961928c93186a3114002817502ee05740808545189a145428c8ca118ca1f2273fc04b06551f2664c8ca718be1c9c02587c90ad1319665187570ea618d431b8629194930d661a8325000a05d40808c6499b30c94649c00502ea3272637c0312145319628d8c6498cf14546514c65993a31363ab875505e639fa622c00502ea3002620c6290caa3052192c00502ea3004002817502ee0c9465047db8eae1d4c29f86330c52080c61e83ad19be195467a4325800a05d40ae87570eaa148c19c832505e2146c86d904d0a863104622908b189a1c943ed8d06989b42b42b48635189a31763ab8751194647bc64f4c4d8c763292622c005064a436c2a1833902ea228480f8ca9116e317a620c00502ea3262192c325000a05d461a8ca709f200c4027815d0eaa1d4428c832b1bc61f0438f8fef0d9610345be4c35800a05d464d4325800a05d464d815d0672013c3e4832498371d543a98c1a864b13dc29190711fae422c38f86350649306e2a18712970b1504220871296fb13e419f90de96f313d427b8cf919ce478c66c4b339fbe429a590c75705720acc3a9853d0f1a081431949698c9a25a258fcb5d16720a245c74b0b9f764142467c7570eaa0bcc7e248cb807e070483148bf8cca25a245dc757090211ec23a8ccd19820bcc0e348a789ea378a3edc51b0eaa1d4421186cb0e82342a2c4c725213241521a5d0db0c6a25a41a58c8719aa013427a863719ae14ec66d842d065a433c2118c4d115e33621a5d0db0a360bc43ab848108f611d408081c70a7a0d2c681863700910d2e86d853d069633dc64784f5009a10b419690cf084631544578d0086970be431b863b07de33841a590cf0846314c4578cf8864b268465f41c58ea21d4c38f8796827f2c843028b1e80871d4c96b400582ba0acc15b827b0b1205ec0028c031906)) (q (ReplayFast.packedGroup 6 0x2a62265c523098e13fc1fa803b009e0e741758009000a1d5c3aa87510ea604044b490ef099630a431b837b025e339454e892f125a2a7c4228fef0b5a13c44518f9d0a7642c436c8ce892d3013c64f452d898e13fc2d583f50076013c00480050eaa1d4431a852d0a4615942658fdd114643bc20684131fde19e48518ce70e821b2a296c4c7009e0e7418b8009000a337c1ba835f1509132e27f85230aca228c7f790a3025e30a2263c3f5009e0e7400487570eaa1d442638ce10a2a17ac31a852d19be148c7ee840d0826339c365874119d5131e1fa804f073a00240028a8b151e25a42638a5708262a1c4988aa9099633b2554c0050eae1d543a8810123b6145461584f10ade17aa263c00506ee2a5420984c719e125a6027839d15162a3c1fa80050a462aa41bb900b152a18ec2098ca71a0225a467c4aa987ea013c5458a8f0a920c5c004800514ae104c1af8a86951f1d543a885190d961c7c3a0874319ea3a3467f800523b630ca545c3f5009e0e74004800508ea11fc2128519151e2aac5548a8b150a114454d4a8b800a00245558aa907922a2c2288aac9557111454283c915152aa6002875315562dcc55883c915512ac63a986dd07922ac25b9ca9f0dba2a5a555c5190eae1d4455585f3038632a43a9908319412aae3a98ced21060122547c40d0eae1d443a985231fba18d42f58cff0e821e62531c5230c7a3f5a52bc00519f2476c61847978ade1e5a49ac7570ea214b42f548c7953a24bc54a84f10d3615cc54d47db8ea22a1c548869b151e1d14675412f806e04ba296c65b19d5132e2878005185a43bc65144c79976001449787570eaa0acc15b81010a1e13c429c853504fa3244683826714c50fd61fa804f189e14b41ce8009000a11d423f84250a32132c2638c508a5b00141ba837718a6476c60c44cb8e861d4c5428a9b153e111454b90830dba3162263c7570ea2148c2638c19201618d431e85eb18a5131e00290ef188d0fd6027839d189e0fd43aa8751098e1b2c3a08c5a898f013c6278317001200143ab8755055a1d4415b810118ae096c45b812d002a13c41af83ab0a6631521fac005055a11d43a882b708fe145428c927318a6315c2128375152a2a743538a5480af182c3028935248e2a82027c057009e14b400484cb07ea305465f84f70a46422c45188a111523fbc80f84c687eb132c1fa936a8e930ec441d44c7999e0a0c3a484c68997013c02b84f70a5a0fd400487490fb61c7c39d8ccd0996304c85888a3114222a47f7901f0506131a3edc4f70ea21d4c3cb86350cda343c291856511520a0c450901f11463fbc3a48c9b098e3002265ccbd02e2304a02bc52d07ea33cc889852d07ea33cc662804f0eaa0acc3a982b70996134c28a87130e2a33b42138c6904f6302c02b80090062231c68780710f7e407c19085290fb633ba463c8c719de232632c893a918f00c402b8503001214a419088531fde0bf41b7837b185622ee0e080a2899714b41fa8cf3009e32d4662868f000a1d5c3aa82ad08ea0adc23f810104b61094628812d048a104c00a8a5709e2302c2a181651915013e29683f5009e32d46788cf3099622ec6458165181522ee3a885190eaa2aaa267c66d1175132e02783f519e21d4428c852d19e61cdc2678ced000a33142408475194243bc61583a506f62a6c54e8729099639ba267c7531ebe33d2027c753009e13e427a84ce809f14b40048749118e228c45088a91fde407c141804f1976332c4648c11098f148c01890df1cfe46fc17e83f909560d8c24784c6809f14b40048b7316f2312c602804f21812e1640d87570eaa1d4c4958a9309e2150c29d8c851992185c2644b798a3200243aa875116f21b2c20682ff16fa00ec5fc4b798e821cdc68548c78a4600243aa8751118e14645b985650ace18d438f89a10d9610346678c5b00760bfc42787c7182a013c1954b738a32148c29680090eaa1d445908cbd195e312439b803b0d96103417f8845203e2dcc60d8c61084e015c1904b73990605a46014b2182e2059c5ff85190eaa1d446098aab8e6e1b2c2248c1a918f002465d88c7119305c460848c78aca159c31a871f1342342245bca91150e1a9c529452d8a5a0fd44638c35194114b646488c707ea14b445b817118ca343a45bccbf0cda3262296c6350a5a00247eb88a1203e22dc63080090c6a2c845558c14964300243368c010c6a2aae02790649193333c463866d1935231e46388c8949b115c4d0496599161b5c15982b7196a09f40b2826714d524ee3ab875303f6456a3ecc7d91819155e27c84f50aad232646483f519ea34146678cad12ca33fc3a98fd30012001452690ef18660dec8f3893b108929360028029006e04ac4d1c1c11865259645f8cac9193232446389650c6e32b445f8cfe92cb0fd446488c7000a25940e2936b1565259638f88c9118e14b40048ccf09f21584450893ba03e22dc63948d1996e05c460648c987ea33d4463c7530ea21e7245dc7411341071636b81c52255197615b825a8b1f33b445f8ca087eb0d741fa451b82ca41521fac65d07ea0014287858f00120ae415987530a360194103937d15262a343038a4c8cbb0014287858f194a0fd6335865d07e9225e304861717a51f6645f8c008a37199c65641e38ae613c2004c32d0a36078c44b80090fb2154c4b147d98fb2) (q (ReplayFast.packedGroup 6 0x463c33e88a11f3a33fc2fc866d1519071e45f84cf19fd071645f88d0806f040401b81c518ce31320e2cc8102d21f6201bc037193501b673f8c6a806f00dc27c82f300121d5c240847b08ea04046528ca30a3e14542b38fd7038e18d40e28ca8806f002400288a31fde328c8ed8c21006e479c1b784090cc232b2027c39d009e148c670404f80da330c0218cd1119e337c27c800903c6339c02783ad19ca131c44143ad9966010c66888cf19be078c673804f00da330c27c80090eae1d4c29e83ad099618d43158c9f038207ec6148c89166604ba265c04319a2233c66f8cb3075a078c673804f198600242b488a31fde29a462744c791463fbc09784ca83c7010c66888cf19be0bcc661875709021d5423d84750202146462681c709e2147429e8ce50c6e33a464484f91966059c2c48c0880db330c0218cd1119e337c27c839d001200143a8810103c630a42948ce106f604bc7f788a300da339c28c84c7189a2a7451f8c890b76474c604406d998613e40978fef11460dec174804f1966220c672853d0a5a0eb4036452d8ea20eb454e45298eae1d4470141e3808633444678cdf000a00fc095851919ce013c26991db19c2330c27c82e9073a00243a884c700da2a4422b8ab880db1d543a98ceb00da33a4220873b0e2501b68c7867d0a4222840368a3f123e16c47ce406d8b6616fc4968f9c809f1c9c6594043809e010c03681e3098e337a291c1c3193d132e2918c28898f32cc1d6c1711811078e027806d073a143c49a850f00da078c027839d001200143ab8755020233841d68ce50a52166426384f10a6a14e46748c89099630a494f85238382327a265c0fb09fe0bac3a9837b025e211480f8f9d20a219f436d86e519ce1d0c5ef44c780da013c67083ad19ca16640f184ff0a1e0e7400480050ea6005488181a1098e43bc614837b025e26cc42486051a35131e0368968875b01b402783ad0c9e33aa1d6c7570a661d4c314406d8eae1d4c03683ad0a6618a4329864f19590eb603681e3075a0dd41bb84c7000a132c8ed86491865132e26581e3075a0dd465144cb80da078c1d683750086013c1ce87570ea6070c36c857319d9131e027839d000a1d4c2048ced185a148c7e990ee875b01b426584c719421d4c1d681fd0c5d0eb61d68c3c898f132c027839d062e0024263806d099614b449d804f073a1024021863d0ae732340b48c0c8a5b132c03685238a5a1d5c15c82b30ea618a4317853f0409132e036804f073a0014265852323b6070c61583ad0a5a305a291c06d0a46195c650806d0a46195c29683ad187114b600284c3190214b40214523899601b4021804f073a1d5c3a986790db233d41d68523119630740b48bf48a4730dc0b48bf6899718d40368043009e132c2b9867919ea1d4c3ab806d0db2078c0048fad0a46211480f85f28db307ec29f86328be71c7c00487550ea6325482884271e0a44aa2b9c3ad000a195c6508c3909863204296c1691801132e03686490995148e29184f923a1132e027839d038632b2036c06d0756010c2658ca50cd23412265cc0f19de05c465c406d8756013c0f1839d099633bc652850f081233dc27f8009000a43bc6178037025e213c3e3806d181d132e0f183ab009e0e742048cf706ea0c5c00485490c7a131e1af8bcc88131d5c3a8840887eb0ddc61041e3809e0e743ab875103c6331428783f5198e17ac32d8cce87eb078c662804f19861d5c3a983f50c6a18e48e28cc887eb013c66184cb0b56078c662850f009e330c1ce80050eae0ae43aa82ad020214cc278801502560fd461281d706f2194c4d643f5800a078c662850f0ae5070e3ab87510a2a070c2f941e3808632bc0b88c048087013c1fa839d0eae1d440218cc70a2a17cc0e18c9a8087013c1fa8cc3073a002400287570eaa1d443a981010b56010c662852309ea18f42b288a1098e24ac5488a85151a16fc1bc8a3d184a0704339852d170a413466681e3190914b6004800508ea1d4423f85190246109445b8cca898f010c027831706bd078e80f881b05d603ec74790510dd21bb47ce8abb0b622a7a021c3f5009e002400281010a1e010c66187570eaa24ac27885330995010e287804f07ea330c00287570eaa040429684c703c618e46648533008613c2263c101000a013c1fa850f19860e742638379184a15ce8778c9a8a5b330c667864f09970eac66441e3899624dc0f18ab28997160c2b7893909e1131e38f87570eaa1d443a9892f09e21e5c66743f5809e0e741758009000a1d5c3aa87510ea604041fa803b098e13fc265850f0a5a0dd45428a9d125e24b454f82fd09e2211428e85730a6614d42b78a9b153218e42d68d030db23e72296c4cb0a1e131c27f83f50076013c1ce8009000a040429686e7081a0bfc42787c711323022373c7550ea21d0c365452d8eae1d5423a875108fe109467387db0826231c55289310b7213c42b78aa08997131c1fa803b009e0e74004800508ea1d4423f84cb0a32109429685230dce339c2098aa5152a16e47ee46e7a1463f7c531452d99be33c41ba84131529132e26384ff07ea00ec027839d05d6002400287570eaa1d443a981010a5a132c66f8375153a24bc4968a9f05fa2a642d684f1108a18e428e881b19de3e74826853b191633cc3738e8e899714b4263804f073a001426583750c7a) (ReplayFast.packedGroup 6 0x3e4488c91cf010616ac1d0834b059234fc22b89ae85d325bc17483c50606078c24c832311163e448e782f10fa6446404183758b560e841a5c4531349078e4db89ab0936078a181c2e912de0b4c44588d708ae103424c875909b213ac3658303064626f2181c3c50606078c23a844d064b1a6c43c83c509320bcc00e801505e20c8c4ae89bb06be152439486d70dba1b8c12e89c112ce3a4c16f87b08647129c25d4303804a007400a80231352489c22689a68603245c033895c85ff0b243e98f91092a446217ec3c907aa26b2174c37706ea37b2169c7d31f22379c2098e6e83c70bd4178919d073e071e2d580831bd907162098300838716742d0820a8383134c26e85ee825f012c01791b8824f040c2789053002a43ea037c41314d209147ff406d9cfa352202bc2c70b76122c3af404f9dea05b476c4043807a0bfa01bc15d065a15742c98d788013222c7c340058086115c0048043006e001487b8481055a11ec23a8751009e0c0c68a404f80124754021c2ad0012433c21180050cba43da01bc009089a112486740098086002402f85451c0a4072004c06d193600dc02b8009009e010c467806d194218f46378fef11460eb2036c0570086233c0278037001201b46628c8b006213fc1ba804d05fa213c3e3812700de059465a41278086233c0278037078a0e7405d80bd187a232c615406d80ae013c01b83c5073a002400287570ea618f427a806d190a14940b4804d23a6071c45081dd10361f140938379184a43bc46584d3187619fc3198cc8824f098c0218037078a0e7400480050ea62a1454f829507de333454d86ed08962a5a036c03700ae18f4027800918de3fbc45191d300da05c4641406d8012013c02b80370c7a31bc7f788a323a60dd41e2839d000a2a647eb851f1611015e02188cf05e6013c01b83c5073a00243ab8755020201b40e18cc719da00c41bb8c2d00ae33dc29e84f10a3233e40938c8d02d2013465188cb187e02ec03787c11fde29a462941278386010c02b8cf7000a017c7c68ca280af070c6638043119e33b427c82e9006e0f1400480050ea21d4c08085f70c76147c0e28c8d189a146467c8127025e19cc7eb8a8d156e2ad4451900d088a015a093c1c3198e00dc02181c5191a017c0028fed0a8a449c0368377185a00fc0e081272022110488441c5838600dc0368cc706ee30b402188cf19da013c01883c5073a00240b4904b187e232c65141c380da00dc1e2839d000a476c0e183f5006e0f141ce81e280db00dc1e2839d05a6010c4678037078a0e740e2804f0062010c01b83c5073a002427c8e59109e3fbc3e388a3064a01b420483230c6a2d4a036c32500da013a192c04f006e0f141ce812f02e2070c65b412f8086233c02781011942328c0b48515189a3202021c037078a0e74021812f064a3352097c043198204bc6698037078a013c1af839d001200141ba8a8502e232c2097c04f008633040188037078a0e7400480050202143c0978cd509fe0dd417e884911620ebc0d0842d19ae0d2c31a903b0e8a3372216c63921e90ebe0218cc1006e04bc66a8375009e00c400484ff05fa211440d850f000a1d5c3aa81012206005427885350a72336c643851b19610d2e3ab87550a6613c44d6864f19b904be02188cf006e0f141ce84090cb63372027c04f008604ba027c043009e301a192c1c31939013e01b83c5073a013c60681c318010c8e1798037078a0e743ab8755020214540e1912109e10b4e66381e38386326a0e2cced03863282027c04f0b560bcc01b83c5073a002400287570eaa04046058c0f180a18f429e837509e2146460881c503c642544518fef14d22fe20f1cc0b0a4a14845ff8c1300be3e346878a9915361cec33c41c58e4e300a027c037000a18e46058c050a3e30040278bf520160ebc5fb8cd917fe07e4893404f806e0f141ce88cb075e2fda01bc043006e013c605812f919e301a027c037009e010c0978cd300861bfa097c037009e233c1a88322806f013c021812f006e33046648b050caa333a01bc12f009e00dc0218c070eae1d4c607853d188100de097804f0086071466b8037008632c40b88cd70f9233740048005149a2a3201bc031006e13d402180090eae1d4c31a8c9d1192321c868804d196210b466d853b225a18aa0e3c169009a1f920e2c12f009e00dc27a835106960d442a48009000a0acc15b8cb902e20714192827b18da323c530826910ad07162a28541191e2dc4681412f809e00dc27a8549001218dc28f812f19363004687856511520a0c73f8c5e825f013c0f1851f006e18dc27a8009000a1d440e284c71fde0d440e3817115222a3433682d3006204bc8f385bf134628f2169c6a905a5071e01b84f5001232bc018812f23ce071c61144c78a3e18dc27a8009114615948e9817119060d4480e41c5806e13d40048c03038a228c2b285610e4e1c945908c10838b301401b84f5001200147f7812f17ea071487743ada3a632020f1c0370086330464e8c070062147c31b84f5001232c40b88fd711463fbc09791e7184e071e1b788ba838b0d444024037808600dc66a88bf193900de467858f05e61d5c3aa8753020200dc29e84f10c52145432a8cfe806f002400282b3056e00dc45f8557198e33dc17481c506a2071c67c81e30092110481c829483c71d4c54989290a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d641988f648acf45cc8b84561859a44ba192c2f505e20bdc21083248347068c8664557893e10b22a7d269111514b616288b28a4316f48d2430388ae00741f9842d0a46148417e849f060514864b782f305e214848ba83310a530ce46b345238e8a1cf490f452185e60bc479a81e31e9d13fe42f888e89df0c641dc437985c60de2267c949245e2472265c07b1b35131e1e484bc841b0b94106449591562542240ce1b111511d60568e56803b032c00e8023096a0b9498d81ae8897123425c888b0fa6208c22a897886070094181442d8ea634b220cc4930d423eca20bc2cf0bbe1db2204c2cf1ee9049e24f812687fb208c439841886970d2c6a78d5c87eb020c1d7c3a50cca0e7a1d6c6d71c5d0e061e5838086f3188c10543758bbe48b21b9c49f1a2d0d9e11593388697355c19c833f1e1d0c9624e842486371e7c031430387ae2472180c02513710ba632c80a485cf09bc80087e685a7222c7c8849083ef0f8425e412785ea0bc48b540cb804a265a01cc52b221d009601c832d09c213641798303004a0cf4197833b1aee35cc3a2858b0cd2352a012c30305d2009409380250072126417982f10196020c88c87f111de078c8ba81f70666360c3a28301137907de01c832d004a138426c82f305e23d643a2858b0cd23a8a0f1c33f22b1032e065802500720bcc0f181f70fe223bc8e7837b1b8e0ccc68841f7804a0c940f1412782ba0bc425f888b0fa63e4416981271bce446473791cf0066020c28185ab074207144d2884f03ee00d400182e712b2045c4a2925512210b9e34e82e686070bc401283031e8e0bcc79a8039065a138426c8d6706723cf43a2858b0cd23ba2181c03905e60bc4181831b1e6e0c9e1a08d6486370bcc17883031e7600e419684e109b21d142c586691dcd0c0e01c82f1066e35bc01c8335066e0bc46b48039066e0cb426c82f10e8a42141d58d6a85d3009401c831b065a138426c82f305e20ba46b38d831ae20cc418142e9865a138426c82f3064e0cbc19d8d7705d235ca193c32d09c2136417982f11ade359419a82e91ad10c6e0128039065a138426c82f305e20c9c18d888b097e0cf419b83411e760ba479b431b80720bc43e98f91063644648e780830b560e84497806912210c9e01c893300d2245a18dc039065a138426c82f305e20bfc0938f471e6a0ce4181d17505d31d142c84025804a0ba44db82f105ee0c6c18189ab09361092181c2e9060626f424c832706032204180432785d223b43f783259ce6245a18dc2e906061d6426c84eb0d9a08e41804303804a0ba422a89b685d30f1401282e9097e222c3e9911901063e448e785ab05e239bc347832485d300e419683ec85cf11544d74025878a00e406584bf11161f4c6f38f911cde104435180d3223200cc8e7888f10b622241748879065a12643a582e7094e20ec1b1836506ce00941f986350606241c48091890b8622b43d1800706360d12181cf91239e16ac3e99119010609e44a19255121d09e61099104804b12641e280cb097e222c3e98de71f2239bc20888890e96129c41d836706ca0d8c34a86a301a621e4181894b11fe0f1425f888b1f22473c2d587d32232020c6f3803300720cb417982e7004a007400a802307e6241431a91890b8624f4456934125da1e8c7ce892104f219ac2a78ec086070f1406584bf11123e3c27784e709c21364275932d252e48244cf42e990f20f14169888b097e0c0201cc0390605032e43c83008127103c41d403985d2126426080cb012600e4178888b0fa63e4416991191cde473c041868f0b560c9646e8978819700e4065888b024f1f4c7c8911906f6473a065c2e909321302049c2e9097e00e44b7888b05a60d2a01cc03908ae25ba01cc2e906060c9c1748303064a020c01c809305e225bc1648499094e12f44458f91239e34fc1ba409389320bc44d783ad074100e6047891b05d20c0c25f82e90112025404982f1064a3d1c16484991112222c7c88e6f239e34fc440869106e616c41bc8f91239e39bc27e87d31bce0ba4192830312de12643a583af05e60bc479a8cc309ce138426c82e709d6129c41d80cb0072000c0938ebd01f6016429891228073032c07c80390fe61e8c18f83fc875f0bcc17891ac86f31d643d04325864a0ba41818327893244643e9888b09810c961748303064a0ebc4b7849901060de448d83f512220c9c48c866d094e12f44458409113a240a204cf91093222049768906864f0b2424c8a31229a16e4232832687eb0bd41f58827073a244a1f7c69b20110de60418303075e023c1bc43af85d212641d6c5ab239e23b443484c086f30c944b7875906f20fac3d0439d8d36129c804437985d20c0c1bc896f0eb2114c250437985ea0bc41d289af06f223ac476437985920bc417b8e6f1a7e1a3c21289a4864b0bc4174830312de0d7425f8d6f1e92222c3e98f91223239bc8e783250e4e3c52192c01d05e2008c48d8325016e0fac6fd8eed1386438431b8f4c864b246c00a82f10046027c4d7808f1b890c0e4b7830110f20de2174c96f05d20b241818457073a0f140f189bd20320c921cec2ff06060c941bcc453136d0c96181844d0eb21364275840d0d960c944de43778fd621c420b432591ae222c178869b19960c92181c49906060bfc1bb430389320c0c1bbc88b06450c0e1e282f10fa6) (ReplayFast.packedGroup 6 0x2ffc13e815f236901ae035805f050619a4216428380d6017c3ab87550ea20a0c09785530e8a26841cd8005193231dc1238c01193e05ac14a439b802a2e7c233429594a60cf419b8c9b21d23272141c005055a0adc12c873f0cb9091e0028c9918ee090c653412f8e7e428205dc005017631e463e8245188502ee8208243048e312203ac00518ee30840d48ca280d7328400a800518f632d402f87570eaa0acc3a982b7181605ac017806b0306322c02680bb052a04bc679827d04ce01d44918a710ffe40c46ec8cf1050613c429e8cef0736337c336860512c90e6e19e8cc50e820a4a141c75114de001463d802f09e6145c2888feb198a33b419e85bb19be19b4535412f9916001463d802f196a05ac3aa82b30ea60adc2a08c6904f6099438a871f0e66044467840bb80be01ac6458005030632d463d8c0b02d60acc15b8c6904f64472035c015000a31ec605802f196a05ac3ab87550ea21d4c0818c6900d604bc3e08fef206211fc6ec8cdf19e202ec626904d073502ee0028c7b0a2e1444662930919d901ae60587510ea60a540358cc5067a13aa035c103189a32d4634804b000a31ec017816b05660adc28b8cf11bb21fe4141806b09c2337c05d8c3d240a07e48f642958ea21d4c23f829489d711fc66f44e18ea21d4c23fc66d0f390a4e3aa87510a2e0a4a23dc00509f613dc63e439b99de0eac6694295899a337c605833719a5053600282b9055a07441cd8326827f225c09f405f982a053423d805f19ea11fc14a80051e5e31fa23fc00518fe017c67a814d08f6305423f901d1e5e337223fc05f1a1633d465f800518fe305464a851b0ffe40c472a8c5a80bf053402f8b7b1a15017e00a814d00be32fc0028c7f182a05ac0178757056e11fc27087431a1237643f9881b0a36325408185391e0e0562270ccbf0cfe053423d8005055a0adc32e8259166e09a4639447b997e1c7c23d85211a161c8c32e8d0888f71c7c65f80050eaa0ab43a88753056e33d4393912b1a121c5426984ea829b1a8c0a68cdd06520acc15b91ae829b005435181030eae1d5423d8cf50a7213c40a68179195911ee65f800518fe30540b5802f067213ec639812f0f8240c4270811280bf0acc15b805f04f611ec159805b01ed053665f800518fe30540b582ad056e142c2868dbf1a12258c1218a5280bf32fc0028c7f182a05ac3ab875508f611fc354805f19ba31cc3668d0b088609a42178a6716de05344b1833920a6143467a46cd80be337460a800518fe1d543a985430e2a1cf438f8f2f19e91aa63548d0b0d9a0a5614a8cdc8d9b325465f800518fe30540b585310d9a200c36c46cd992a14c43548d0b197e001463f8c1502d600bc42686cd1a1237643f9881b0db3443c63946cd8ea21d4c39b8595217214842068ccf16fa33d2354ccbf000a31fc60a816b005e325402380750ffe40c46ec8d0910060a0c639812f0d9a1aa466e46cda172258a354c47b0566017407b46a385660adc13d465d800a1d541568751056e197233fc00518fe1d543a88239048634243a190a08cbb095c85045218eaa1d4c8ff44eb84ae41a2270c00518fe090462d44c187ae130224ac2b50556095a216c7510ea61d143cc4325821606b217ecd591aba0cd46ad42f7955a291c54d852115650bce00a81b101fd049e14087810e761e7a065c07b0e82381a01bcfe9244d0076256874d07f2121c25b88891f1e21d43bb8749086100564878989003a267c254848d0196049c25e888b0fa6462c4a188891f1e1d4427084eb006e260400a884108ae114c4b0871312f20b74717882312ad00de4c4848d133e0bcc17b844f089212cc2218e2912f21b5c4118f7d092a255a00ac989003a267c254848d121e032c09384bd11123e3c3a889811082258400a832508b24d3417e401593120b744b7890f003a267c254848d0196049c25e888b0fa6462c4a188891f1e1d4400a80f5265a25440ca80e31156082c49382fd042601a44c783f3006d049e1e283e107d225cc093898e803b243c4c4801d131e0fa40659209085a029c24f8973011e45fa31ec795263118ee44d8e650f3d18e63a2879a8c57185c73545f9895244022f9c3e90bd70b6484841f7895207da2d8c605112516860b8816d1a7115ce70f8e348aaf123425e454f86663d62273c1a91ded13667ac8f6f076e3802267cd8302c23b32265c2d90c2e02b43bc444b8f661d7a193c2b90ae50bc619a8326802b26242fb82f1002a112c487848d12e612a46d084bd052e153a225c2f107ae0f244884015802a00744cf433189521dda181c2d71b410bf6225895685eb042c6ce42f1802a032c0938655099500966b783031aed005617a82f1002a0f144c482fd004a127c64b839f0bd2020c2538330804b262400a802507aa271217ec98905fa0052198c48d0976222c3e980ef058a0f544a3430186020cc47bd87231e550cc639087271e650c067988f850e4a3de200ac01525ae262425f888b0fa610b4198849b093e0c0401284ce866312fc44587d3128648644b943038662361a011c4131c31005627392d709b2005417880230aae027c2d085eb13120fc418180250f423d1c6e88f6b06f626c22d0c2cf25ae139c270862d0aae008c00a809f131e17dc2d092ab1f7916864c485ab0b1d155e065855725ad163e7e684be8ae700140e945699e8e)) (q (ReplayFast.packedGroup 6 0x2504274c4a71261111e485892d017e006c1718753020e0404469895510f224cc4bb888b24f6227205fc92d0e4a245403387a108aa233a010c1611829006e496801b00421e74392801b0042266c05f898d1216253c16c848b11a102fe49689948043006c49688d911760b2c01087a112aa265443c845512ed008627484e30c5a029200dc0bf0036008497340bf933623644a7892d132a02fc1648499121625c490687d3111607dc4c240bf925a265424c8217124a242c271801b0202178499688f50fa63e4488c8e6f01061a3c465895510ae220405f8de51326111c4b6902b12fa24d603483191a6123664c288d9121524ce24584c092630fa4729492f8916403c248492d8026242a495c2e1031d24a608d8768924f48348c58af28abb127c3b943498aba01a41a4492382421b32490c58524f1247e32f83a08a7f14fc10190dc90ff0fe4255836310fd247637b823304fd0e3e1098fbc87070c44713838f0706106c2414755809e000a273c4e71b5d11d60b88fe088330f5c23a42b78eaa0ada0ddc00503750cee06b8418838b00ec0e241e38676078a48dc51f12d524660028e92909b1e444264797820e1e5a422c2e31089245e24f8f969227141c82349118a16427a2b1c2b10ac50c9e15683268bab1754938490f800a31fa09bc0fb026d093e16a824e88f70b6c23d40bf858202fa483c753266124162898b5485330abc5f5423b853208ea481c4ab25e9240616c935283c30b540f041b5859e06d22b1c2b90ac5154e3c9855291d712c46ed87c7075522a625883ab0f111cfe3c89318885b10b43f4418f8ea2063a1bac2e305750a3e167837480271d4447582cf1f7e240447582cf020a0404170898512060f5c00981d90b56266c4a7898d09520a3a009c2e11202240c47582cf0026127c2f488a90e7e2fbc10e4903930a240447582cf020a04042ef81d90106266c4a7932d11f21f4447f490191d60b3c45d48ff87ae34ea39fc7710ee61cfc3cf48eb930a23668c2894091af0b04906488391062552325c64b0cca0822468c3e921211a96352869709a1233e4df895b10f226d2466d2ab24f9232e08381011695232639b825c918f0fe40e548b7859622da45fcfe71f0522ee3a982e51f7d1d5e081874991761d5c3a48e368eaf09c43ab8ea091773b8c3ab8e3e916f041c080825691673aa40b08d52915317a41678e0c9147040c080861c913b3e443e982c31d4a4a4a44cc08f24e9225e1118be0910f221c44b8e15067a384244bc333066e384a443cd211a3e0cbc6914883850e257a42bc82312ed0dd61098374909f1e7c7f8484d8b9621343c5846f08f23fc415585a8909b0a9c1588ff108e616a23fac5210fe90ff638583fc90930f2c7bf48458c460ffa402c3cf07aa28522dcca2113ba277c2dc89e286b30fc41f983590749200e10584f104091fe600b90e48fcb030c8be84bc8fb7082c986865c802f005c006809e85cf0b9c90647d989560f4c3e4c31907811f1e0ce8fa68f8b142c7fc47b3a2fa030a1d5c70b0e0a01d21d4c74d07520eac41c88f50eed1ec6046934323151e662d58bd087fb12c43c241cb8926035c1fe41bb8376072c15d47978a6a1a2403a46f19bb219f43f988cd0de11d5e13482651d551d2671f82671c451c96031891489f31dbc23787891f7e13ea195c4f9009a05a41958e25214d137e26e822b09be134c23d4721859e04d43b08ff10ba601d20b3c53b1fe216740b340438a0e00bc82480428e03017481646ff8b3a14f403a46e987423a2400146d3890e12ea03bcde700ee446215bc2b70ea20ab400282570da51b9e34087330e31179e38c8b590e25005600a85e68a0b005428246d9802a2362368c0151a5d1b3600a930a8d5b005436846a9802a2cb2351c015110d19fe00a86ac81ff005407f465d802a4b1a2dfc01516fd162600a90a48ac700549644553802a482a292c0152691148600a927689f7005487844f1802a46f2266c015223d11ee00a924c88cf00548fb444b802a494a1c9c0150e010ace00a9198852700548d34283802a465a12cc0151ca1068e00a905682ff00547214167802a38c203ac01509e1009e00a802680d7012c0648df5005d017e02f806b0e761c6a035c07500d6017c0d182591902017c03a806b0346096415b82b304fa32a464c80050a9205fc0b3872504ce29b43a0846684b31d443a9847f04b232241a08bfe84b31c6c3a0847b0e3e059c3a887530a4a1e7431a85631142206c12c8cbd211a31c212cc167213631843a987510f3a18d4292847b000a0adc156825902ce15242c48183050630441218bfc848f122c2548d2b09760a5c6a841a380d601d40b38549000a060c539414d891612a422540bba2fe272a03ac005056e0ab412b807500be053405d8b38829b1d0438d407580be01ac80e87510ea601d423f84cc80eb017c035901d0a92001415682b71a1e061c2669043034601d43a08259048e294203ac14d00be001415687510ea60adc4d082930cc2096405d8a5b14ba28e452c807509520e4c44e8a5489d708543ce44e1a17a09fc0a9402f805e4352216c8e31f1e4cb20b3c00502ce10b463c4167800a05b40b38c7488cf001415b82ad04b2091c527442d82da058c6414295852a10b456185b9158910b62df85bb169d0a565a88ac70b7a2d6a141cc13000a2ff460182b3056e) (q (ReplayFast.packedGroup 6 0x222c3e98f91223202144ad848b097a222c7c88e6f11123e3c26485ad0b6a225416481a112f607743a5846705962d8c7ed82d7060608843bd883f0bfe19f407e4947975e28245d883e90916129c26084c9111616ac7c88235128e256e59f849112af11545d14947832a0b8416591cb257a03fc4a3494581b225f45d78a09172e48945db81f7930207da436c7d325950bae57a86df159d03665d78b1301b225fc504886d128a2ebc5d9848b0bc20f5c05684c105d62594445888f01063e443e88de5110239bc0618b8b167e1a3c034896290db2ebc589886d128b106456f477d842e1df2436cb1309161b445db847b222e1e4c2bc85f726ba25445b185fd026629e410b81848c07156c146873081fb03f4436454d82e2351206cc97f14122ebc5898bb109160fa44ad82c901b21e8490f80a50bee3e4c2d582eb23b202b42d1895712c90bae5d9839d174503665d78a090916256c5d88b130c120bac4a8815d026603645b142eb976228241f4848b162602b42608a0912ca02140458bb1249e2b7c589897b1116223c3e98f910fa222f46f38e6f239e030c34785ab0b5a001c4a28b3f12da0344175896f0c06153432149858982260644587d31ce525fe5cb8a09175e2c4c1f0808f015a25924becbb1141210e45cb4979819e009a4bbc12300e925ce30586110b871a6434885c3116322c443649718896487a352c2cb1f490bae17586a480ef0bac03b414185d605024b7c2eb1c591a4e175869292db0bac89a413785d604da005c2eb00151ebe17587ae8f470bac3d1486d85d621b243dc2eb10f525ae17590ec89a30bac268496985d63e723d6c2eb0f591ea617587a892cf0b842f082cb032a084c91e827923960c9c04d82831d6a1f6a4b2cf8b2231258e12f8a7892c31424459495f8bc237924aec19504260b843a984b5244a2114311932905763f6434482770e31256e5db8b130be62ec24acc2231305219e05488672659159e163856692af020c413495586c20efa2f3d1cb0bcd254649980ad1112204c0f7494fa60603dc395823692970f5c26549498022102a4a3c39324f925163e9911901060b2c12f821d1d2d06ce0ca80e3036617dc0538848928701ec0ed8e06928334fc7f386d291ab235444549378506082a492c48d0c570b64315490d979e40ba2a0c88511da21a424c8f8687870c2c46e42ef8f221022176c54112490bae17782e5130e123417582ed126e12ec44483c312fe393c48680a707ae1ef2177c2ef13391d2613185fd0e9124f605387bc8a270b3c03d830d0a26145c3b642ef930e123417782ed0e9a12a4861493b8af619e249cc49d02021daa49bc4a7130d24b61e784b8924b404402e92088dfb1bf48a38477122a41e483b861f0c3605fc8ab8074922b08cc8e4490f8d1e43aa485c1c121b90f0e25582ef05d60bb48008875241210c405386d724fe0f0a475c2df0e0e0ffa46cc405257d234e11182890f49213630d884c91a317943b941678f02059a1fec61f07f9233e42287a091971bec3c9921e918b0b9472743bb894e0eea45fc48b117e2202461c68f1c0d22ee3ce8062916f0da403a48b38faa162a454c6ab0505229636b843091471a840e5477987961de244ec60507b21de208dc217023615f40c34883877e117c25c487f847a41d242bc4cd01ed20ae0338a0a8feb0f2451247bf9e56361c0b28ece8eaf1d5c7a483331eb91d5e19f83391e75132e368845f09951c860fb86ff9fd2235a378c19504260a0c9888bec8a0f0b548a244f785b64582264c2c91dd511d62e88074839b07345ab8be30d4e2fc2136c4f708e9010e10881b28063080c03c8eae805f14c42838031008600bc3e087bf1fde40c440d901f222a47ac0898e8f099246fc24782bf0316088c136887e8da30b641eb86171b4107de24481f68d5b0abc7e046a3a12e0f647e4467f8a6a1ce42c54013802622a232ec01311d516ee00987f48aa7004c37f43ab80260eaa0b3c01302cd1496009872089bf004c26f42f380260bca00ac0130029141600985048a43004c36844fb80261ab2276c0131055138e00986a289b7004c33f40ff802603fa266c0130cb911ee009855288cf004c292444b802614821c9c01309f50ace00984cc8527004c23d42838026119a12cc0130895071e009839282ff004c159412f80260a4a083c0130505041600982588207004c4624101802605fa03ac01300e9009e0098026817f1c8c378401b86c6240a009c90b11b222dc009899511b202fc2dd801b0206227408088a5020a13b44aa812f038e074c15381071326215c14688b31d05041e00d8103113a040445285bb020e1ce413e8882838f071c4ca40bf802616ec00d8103113a0404452815d09c6136c08281d103aa0a9c32d879d0b1a02fc39c875712bd220e44188a2831b127c0c645bb8b762272459c89d0036040c459489d80362e7c492485793261a744aa47258cd2290a2ddc10102060082267c4cf0005159e2dd83d509163e4a223d1710ace3d9419f8d82817f040c08388c28043363c75d8e8702c2358a00dc01b0042084c46c4021925a2654485898d017e111c1f4872500360b8449680bf088e122c081879d1336249425484bd1116215c7df890f0042325242bc21f088e24b43ce8101059622744aa4725803608444a0899b095224c2223c0bf0036263448584470422) (ReplayFast.packedGroup 6 0x1234253920d011e0d8c079829d012622420adc0ff0cb900c62268031091a280c4f683cf094e12f444587d3104611245034127884645da018c44907ae113c01884b3024e177c167815b097e22244458f8f0fa605d41d9830f05ba08f43958809094601ec703849f04f5128e24689b110910ece5d6882316910c3e265897e84f73e7c1d9866d061e0ad40d1805b04f50ece05383a1070f020c8bf430f83a6075c28c83871d3505d616787910a7e1cfc724851307da25ec793415b859e0b8406c828f12c626cc7274127889e00c431a81a1084e17d425f888d0f6a1a9c4d681270f3626ac7b88e6909520fb41b785e11c3a36347c080c9009603843ef87fd20121312093c4b3084e231429f812702ea17f40fc8195108a4d5c08d83ab1ba60fb4186815a82eb05d41748f0b05d2199c32a89a3030a49f453f8a510946297a174c66d05d105d672e8d7f1c2e3d547918ec900d247320adcd7f1eaa0ccc7a141278b9e12cc387869f22ca0a0432b82a9132d040e3ca807a806311241f983d7089e12fc44587d3137a26fc018879f0a263d1c6c1844706663d6480e84410a6e46cc457403187e60f5c22789bd006201ec724815a80630f5c22783f30a7e231425f888b0fa626fc4de82cf0966040c0ad869f024e00c40ba41039c0e17a48c883b50f8614a486781031f3e01040ea88cd1011056e1eb844f07e612cc172853f118a12fc44587d3137e26f4167815b061e06541d98374861f0f5c1f98809133a0c3c29488870faa162c287800304822d0c59d890f167926fe5c48823167126f63d085f50d4e3dc21d9c3b308861c1438583a7128a0044187905b0a5207644ddc50f0b15056e78b8d5b06720ccc78e815b1e2114fe22089a082eb1a7c8b28127056a14fc26181d902ea075a4dccb9309962c32495c195125508363c7820c936f023c5ce49b59c0e3e7c64b49b3807e416a4d8c8d70f9e035c5ca49af8bbe3eaa4d6cb89167221e45c849ab975a2d2443c8bca9353208c4f648af9ee23c9c7668f731c3222bc6c148d1859e1adc46849a78d6e01d24bec97d0132009a4d2c2b300ea048c92443758ea606541ba49a38cda199c5a64657a4fa195c90f49a1a4fa1e34904499f8b4611aa4cecb1916060a2457f499b8a5229ca4cbc2b50062075a4cac4a71281264e0eb81d50246048403a81a31c9e10148b746a793262d145e386a71751264e8398b470d362cf24c7c3e907c22e6a2e7c2e50b9e176c1d580130c9249f24c6ca07142212444f645738952281c502857313c925f64be80269313065410881d08a9b15343df48f191e223dc20284428e2308ac38886d8930f02b458e49838f6612fa4c0c74104b525fe58c87f7160514a68ba81e30a523cd242bc2d91d711d5e1708856804b1d5c012497d834641624bdcd831e8e3d641998b1e92f30fa45a749638bbe0e3a118c231031d256e366897891fb2f1c47e919516d5255e145898292333f1c7dc4573879215cc996490f87c2129c48788631c69128e14484a290932cec4338afe83db185c0f6932c86b7125489f402f82ba0cb40c1835d06b6338c7a08e5b1ea63b1c6be802f00051e1e6e68dc30826365a37cc5d1038d01360268bae8de31e5416785df082e1d8435586f08497246410440fd8ec20e4a06cce07051e146416785dd071e00fc0ca896705c244340c7919b0d0a0a0c2ea8074809b013406c8a0904962e5c07e86f9176e177424682cf12961304589888b071e1f4c04180ef0582259c59f46f98f2201ec07e404d975e2ec450483e9009a03645049193091a460c25e8adf11160b3c3e9824b172e01ec2f48e070f3e38cc35d8ba310462cfa125ca0904960362026c04d1761103e3c780a5243e32ac4ab40098fa6002209ac78f0ec202944ab921e809b282407e81350099092e24684c11112222c3e9885d081d04d606c82cf091a28241f4875109822224445888f0fa6207c42e87d1081e2e5c24f85e91c0e04d45d9819505c60aec95382210d1e06547de81d9042204241298a79167e0a34160824a881f129c246808f241a235c079911111220d8c14e8b3f0b5620ec5e8840f1745013650483d700991496003896e809b282407e848d16262ec450480d90a4a2ecc25380ad0c121304444888f102640043e888bd03de0f0406080c30e5a190c0b4804d06720c8482280008a4b0b3c3c780a50b2e17dc5cb84a7015a13044318848826b1e3c3b08525026a03fc37c87868017420400549578dea03fa4a3c60920dd25162f285d300e9243e25380ad116318244244895976e36445b1487b828a4be2175c2eb15ed1a2613b8689262d20fe09981ee907b0b0407740d981b22ed23d6c5ab26290dfe0998e9e85f70bec1bf47678afa46a22ffc30901062372274d2bd08f5120645890f486071eb443d40d994122ebc06c80fda30a2b7a06cca0901b22ebc07e8bb30606131c5cb848b12ce2cfc24084c0898f122c4c244679302131a181cbaf14122ec43d0830309d22b7a181cbaf14122ec41f48bb306062cfc3f488ed10d224ca181cbb3032a122c1658303176e464c25e888911163e3c7c8883d1cde243c5b1430385c2472c052921f16b21d9a07ec0d9128a03f45048baf244a464c1eb830323062b7a181c967167e21e44ab40fd928a03645d88a0901fa493c56f40fd975e28245d883e90916251c5db9193097a)))) (q (q (ReplayFast.packedGroup 6 0x20401346d187ae2412352c2cd020e1dba1e4c3d507922e6a34fd21915d11a6e11281368c57106456e45eb88322b922e7c2cd0d8a1db22dfce71265916761e48a04867f2f74077432b867e0caa270cf9109c1162e4d1824a8ae70b244a0454da32a27fa289c2c9146113ee0b78e7a89c341ec43644cf88f20d5a265c3b71eb910fe183835e887b12c43c08442875b2a9c8ca8a64872311bc857437989621a7a1adc1711a990c3e21f8184860b11341f64279822e0d6a13ac537030905f60c289bb02f909360c2817d0a1e4212125cde11db10586001824b1ab60584758424b82d640da0b1c7bf0a9a358c0b48eba82bf000c0b1816d02be3b0a0b1cf1d02c63ac20e8c253057504fe02d818482470c141af40e588de11e41d2405d87d20f8459240318b0a1df2009c44906f2113c0728013091a281c507803100f617845088d250d3623a447688710fde21a43e191188063004c502844f141e281c072837900620f241ce8a110bbe442c20b84cb0d66284c2b982830495004e1bc813f00f603942f0844f0062259c009805d07ae12342e784a91ce20c3a02ec2cb04560b7411e9369166a138408b9060802700c409f80e512ce17841bc82cb1326231417280130246418402e82e51326004c4b38e490bfa113409185e1124609740108ea714e6145c012413f87ae1234072844f06f200c4165813f032a48f4109827905c2472c141824b1fb2177c15985cf02a212a425e888b179e23f209fc3d7091a113c018813f097e22244458f8f0fa621744d689b11efa0eb4187413f896603941bc80310ea6029490f88c5099604fa072c44f06f200c40728a07141a283c1ea839d142201ec1f88a05089a221c1268a0281cb0de413a807b091a0f5c072844f0062144c2e783d705c20654165840712c2393c090809b133a26240e885ab03f201147e78391099e29f213ac3d701ca0de401882390342109c1f8840712c2048473080031c32032422688871b063d1c0258275122504fe4cf84a1087a120a072c44f06f200c4072848d13ca281c5068a0f07aa17ac1ce8a1314221d4c03d84fa81cb0f5c2278379027e01ec25f88891f1e12cc01882cb0472109c22683f31cc2360c7938e190096032407087e310660394766901d11e208ac18785fd0b9d04fe1bc844f0062263c1f88ceb09f616fc317910b1ede113409f88870a9f111c6c18f470b1614dc2a744fb8596029490f88c505ca13ec385880920b63ea40cc859d0d4a07622e7cbad17920e745e545bf891a1b445e5898517410de631580310b7e259c3888789141e1c6c31585bf091a00c41bc8a13232a22ac4fa4379842606542e783788f1318ac2df821300621c4424682cb0f2617245098a11095224322dfc7110c5600c4506844f0f3e283c3d08789140a0f7c25f888d0f6a1e2425881951f1223142df89f51b9208440fe89c91bb6156c14591408e2318ac018890f12ce18ac48782130e22065401882cb089e1c6c3cd828f12c6177c08b80171b9222ac17090e4921f1c44487496189661d5a487c79f00621e7435d87510c5612cc1708eb5119b4a243ab47118c56065401884b10e2248f4109884506f211142e7c5cf1b911c46227862b0f4200c43c4898f0ea60b8c75a8195059623142df80a7099a37240908211070e4912315c449119a1c4424689e50c56284a388c44d089e23343cd8031132a381c36286b312c2177c38d83d7097e22247c7803112ee248c388830f121e2e4a4bbc3d7097e22247c7897721920c3c5c9499592c2113c466879b0bbe11341eb8031110e0fb44dc803112ee248c22085291d4e14d42c84977897e22247c790c912460c3c487ca8300d226ca466c44f12c21e444668a071422283c1648994919b1134466803112c2113c1eb84bf111e1f444c985e10f2212c416588c5014e14fc47882b5045e25dc3858631134923362268961089e1c6c01883d7097e222c7c883ed110e1e442e788c5119a029c29f890f0cd245fc29489b7171234945c84115822a23ea4d9c98713051b461eb848d095212f4444888b0fa6217436889ac93632eb40498ba0935b2c440498b0e92ff0c1c02249618062113c3cf87a1118a25fc22789ad141a28141ef8960935b00c4227879f0f4223144d6897f8892381c3628809088a113429f83f312fd26b6227898f12c31134018879f08920fc47c485fd118a45e425988871012416c29f89ad022e060c4b09248935b08742c98b4d133509e625891668497084c0ca82cb04f2074c6e48671002e0484125499d85963eba2dfc4b10ba617942df83ab1bb5265e35a82b28e230b743884977859649f432b861f12ee074a4c9c1991ba525fe259921f08861e8423e85e9136925ee1e7852892470b2c93048cd8062101c462927d1012416c30f88cc921f0b2c46282e50e0a1c2c4048dc920ba0ad409186d887b727dc1ed89f8920b0f2451348cd8b9e0b9425982cb24fa195c30d8992910f0c3428b89048d4b094c35244458f02111227dc8c5243e0294395880909f5212623186d2875b0b741d647c381061b4c25f8463078a105417c83a08f13381c36286b302b5144e170819505961d4c46283751d6a02cc05884cd1246026c0e881d903fa17a491444cb89660b943c88789014a442c30d83aa8947127c29044458baa0eaa13dc445140d05d61ea89ee81e71f4c44586d28127) (ReplayFast.packedGroup 6 0x83437d821b0e9227d45658b67249e2daa2f3d119239e020c3d645c98b92218c26045c987ae02b41df456787d624ea283c13312a110d644483d7015a10d21d4cb4d00da29ca1cac2e5014a487c8ec853b0332179a175c41915cd09ee50889db0ace2832127c9c9147629f44988a80822b221c44a401d891a0fe41d4801c805f04540174057894a4624175402f891a093c0178a13141e0b6413d8a13141a17e447a8f9105b2276c4858057140a28444ef849f103d00be127879f091a252c5e483950f863e0c44788bd11124004409801323262f141f4862f130e18247b783c103de3ee41f9831702622a0c08b802e872b2f141f4821b15d23bfc046924f0f6216f46dc8bcb0b562e841ca8ff284f7004c283424f849e284c16c8a0f091a09ec283c31d00990ea61d4843084f74cb447d8869125a280c25486d304f5093e4a58bc90b921f0c2468f83111621743e988890596261c1278b6d05ba08ac864936926063f6c2a18bcb1cca177c25189b0849f21d480086e303c22a0c9218b930632240c23488e483c32094409828b049e078428345c9929627aa270d18915950df60568609107d0456270811514262f1438f837d15d2004c135919316da0fa424684bd111e22f43e888892002204c4c388ff0c1207bc3f283c10116190c320852d8266229a1bed24f0f6214b45e585ab0b922e8208ac37d0026013413584a90be6283408a85f88be712342f9888316cd0df616c894b13b62834485837d0ace28142d58a110b930b3435d855c89c324944fb85c917960b2c509848d130e0f5c260888b111e13843e8821701862a0c4fcc06908ae2e4a4fbca1313d7106457448838dda3df2430c86910c2220a4f3c6c71e022f423d9c3d7015a1ecc26049df8b560b641be8a0c93bb126c919492d894e24b24e2c6090b1d270e1e086430266378a4dec6dd1095242e25486070b7a454a45bc2cd1379187e4c4921f24fa187c32488b70d6a42d2175c71f05d61b8c56b44f9859a0b9435d878f09f21db405285971215270624f85e9103d065e0cb9058824f114c09349bd8d8e226c9a5879e80e70b343c8873f00e50c7636e8d2a80e7487c05282e501460b3418e884d07fa4a4430f85e7020e4a0c3b6816d00e602e24ddc79b1da526e6224804c936b2fa49178afa93671bb473649ad806e462a3d8c18b0f61269608a88409347130443187d8932b127c2b044818b3212024c4c70d0e0e04bc45bc3a1105e0c2445b4985901e44da39cc0a524fa1ce43d0416d8c9a198c052416b930a26240b5816d1b0926266af816f1e5126167408e9902e234da0e6c1cd1e610ac6158907e83a7074c47a462180ea0e6c3104977893a1ac43c44921893a24824b1c14b1a6524061bc8f89089246441da862c91b30c5c2a34393893e1e542ee876b0d564c641538cab109a0e4c7a580748b771e44426921f014a14ec49c42df8f22213416f85ba90e705c473c484f83f61f1a41ac28b21a5207e1668fd1109d1f261e887c88f070c2c1c1465d896a17442f187790a0a487c07f876321690eae1d083a306160dac013415b8cba17442f1815b07561acc46c465d893e39d411a84a30d8a189c32e44e3922e127c3a886250c4e03fc271810108021e0c2ae920708491eae24f81670f8e112a3bcc5d10bc6112a388c5e30945074e40f87ab0312074a328c6dd19f63e8a300c2b5045e200a2ddc84d0f2224e408085d70ca205fa1fec79107fa1c4218ec84d0f220c7483c870d0b7509ce41a84d083e30b0413986a103e10cee13988730675074e16781d2855f13e4157933a8bf718042fd86928ca3112c85a448f87f2228a090c121004d0f1e1b186050ef10bee2478363078e0bea054c0a90ca22402494c7d90099152e2af80691a250e062a59086869f125c2de809524320d3c1c04921859e1dcc5e88bec8e0334d45f645e5859e179428587728d4b0b3c2f289288a971c042a54231832a0b6c11845cf800635f40b78f628a9714f480e82088643152c2ac832080bb01744f3431d8f22213435282df89a60c72142c2df07fe494414245bb8e0e112c0bf85ce863b187c2dd4303863a0c7c181478594462f649178af081fb213420484170ec203f42378784922b486456c41d383a6350c3b945d3893a16ac3b185d321b11e1635587850c3e01d2489c2972419174e17c842489f30b2c3a9878f0d7648543b085d309f1243e3c88417109a487c052853b020d21b60cd886c80871334021426b84560b74165930304d524363ca889a84930a8c12441b3842206ca482c5ab17a22d8211dc1431241046611d811891fb48644ed47f58d12081a17fc2ff0fe923c63768d2a84d709ac0e38e2e91571d341b186051f860ee42148838910f364436e8b6890f72c649968bc890e3156478e486d85b6413a2b3c6090acd212e2548e710eed20ce1ef83e113d50b1e163894088bb02b422e4805947244cc52d459d87ae16721a4c3e7069100ee01d884a828301540a047e387ae201207ec78f01f91f6e10a887a8f8b0b3c4b146f18b921bc23e1c01300991bde37b89148dfb1e4437e4043832a010a281c7350f89137e16d84de838b140c0e243a9895e0ea227cc78f09f1050629781408f7f0b843ed47b1858a1ec2037c03b00dd1e2616785df0ee51df697187728e231e4442682cd0d4a041c238876d0bae05fc1d592be8103)) (q (ReplayFast.packedGroup 6 0x114c12f83d7161a292c03ec06906320d1a017cb1913ca12343a8802f163a12a48c49195157a2c0c70382dd0456432490d86c50d66150c36c402f859a2c64246873f162e00bc55e87c31c0e3e0c347888d0f6a3adc2fe8b030dc63f8c3948a4b0a924b52017c9e507d212348c188e7094a029c4628b12800300044f6807d00021f0c01781a112a62d0c0f08b4500e3123425283e9097a223c45e872d0fa222248008869015a182445888ff0f663ee43218641077e1f24042808b000e01c429284f508d20d943e087fd12d6171c34886db0452064a0f0c4a50e3e12341f484bd111e22f43e888892002204c056860911fe1f940f786430c820f0404584f502d305a46f1402f800201f401787c303c22d142468f831112400431a84a50342079c5a3879100f6029422e8b3a83cf0f5c056848d1f06222c7c887d3111240044a984a507de39cc80491cf167a13f4348845316721f6430a848083c3000403e802f0f264acc88b847b01fa17f459885f7168e00c42838a50805f0004017407d800227b4000807c83031a2c11b415f8cda19a40af413787c225e206dc94f250101f620c8ac080ef3904779842f1e1900be4a58b4880570bb4849927c800300ac017807700fa2834000848d041a013425283d50c120604507813701b612dc48c89c88303115400040db91360b2c0c0407d8002083402684a507ae01f438f81370d8e2f4470385ab091a155c445885d138a036a0c0c9e704f1036e44c8b9a80fb00041eb807d055e2f445e085ab138901f6165807d0002083402684a5026e0f5c24684bd1112222c40980da826f0b2c3d0839481b71b0497f92d317862dac1be8a808003083402681370e3e1294165807d072a17f40008a0d140e0f543048e35111e22f47dc89c9022e4db2000c71f0f42123497883d7244e223c45e87d1111240043ac84a50342030c8bf80070116021404780db0c12163c2e48fb90c861f241b28551000220b42e340db90ea12944c58b67174e1b8c0f083f91f6210c406d831912dd04de09b8a0f17820fa4106804d094a0b2c03e8b69015a18242ab8861130645fc2c7888910322304045900103de190c29683c0826f08340268367055e36ec2528137141a28441ea8149896e4bfc4454137855e36ec25284c1111e22f444490011026222c05683d725fe2f0c5b586090f6645fc2c781ef0782190c045852c80ef00bc106804d00560b2c274807d0bfa01dc17284b50292243c09b818113ea27243719209014e489c09982d51112204c41292ef12ad060624684a5097622241eb80ad03021ecc8bf80690106023c0f08b5f12be2d720f0c6e303c1060624684a50976222c7c887d3111221d48008a8114be131c88c91cf0dc629d404185ab1bca29cc18c915f1205052610b81170302248c12e87d5132d04de2528a0f07ae02b42ab8889200221d42298b8f00e70c643ec89030bee11a40394077859601f42fe84e9121e0834026848d00ee05244878136829312945088573140d04de25284bb1112222c7c883d7015a052437181e1026e085c87e414996d634945b0413794ee0e745404077891a243c2528a0f16d22ea45e383d7015a0fe43a584c709722e74444888b0bc2204c43a883b0fa64464041934114fe04cc0f785f7076201ce452927c805700bc03980770436083409b82cd00fa013401585ea80fb08ac8648b592436482403e9335029202d2015c48d094a00ac4ed89f5141a0b541ea84b71112204c978894680571234252862b08320f5c26080ad0f66182449f8acb22fe222401586e3010a400421a87c901b607842924137809a12943d0827b243e0bb42fc8ef323120c642298ad880ef0d9c38f820d009a129427c848d04f60bac315841907ae1ecc26080ad12ca13243048acb0056222444785b512a2400445e89c280e700bc10683210c6a01342528073091a17ac09b80770456432490d920902624cd40a480a7101202d4835807f00fa089425c888b1f22079c4ed8a11254a473c50285ab0936374c1d28309089508961e2861f0b39079e24684b91cae222c49f8ae71f2225442639009239e166430a85c2826f1e4444d4077805e0834026832100e610342528077241220248358bdd0bd6123425282a513b627d4508818b05aa1d2c25d88891116204c41b87d31f2241bc0f38227044a03bc0768e6f239e166401980870d3204da152c3d7091a129425a87530972395c4458ae71f22131c80491cf15b61a3c2d589dd11ba0a94057c309070501de5ee848d015a24244ed89f51422062c16a80af0e9612ec444888b106e1f4c1128076854b0a942ce8de507530f5c1e78a02854b2f742f5848d094a12e4444888b10d2204c80087d31f2203bc07680330752276c4fa8a110316021c16a874b2012473c15281e70d221a642d9869a8753395c9068adb1bca20bc56c8361120501ce02684a5091a17e4166879100e64c642ce8a0509723fa447e432186ce11ec3c985fd0af24abc22b82ed0d7e4cdc12e821921e60ea2106c44900260ff410688c5014e109c2fc85eb0be61d6431583d50c12129c3698889111e204c80088bd11620f042c781ef1f72190c1df80590aa2156419083651616214c16a87fd128e171a315ca0d08322b8a1fec20d00260ff422485f997ba17ac2f984a712820bac50845f38c56281a2f5c5eb141d08367c480131196) (q (ReplayFast.packedGroup 6 0xd341a384e105161af21a6c4a5060b2104270416b91161f4c4448f8f075a462c51d40f98082013401482cd05c24d2c2e188b70bba1a3c35982830f8e128c07c83c502be07d40d482f908b215bc0b541f587ae123451489fb232a28b20d4c487244e0fe4437416b87220d7c1d080f70a8a4a74403415f80d6489a07cc0290bba0b349a586b30b860a0c3e384a30a3a22dc0a4836f00821c5c02686350eb20b840ee8459012e0fac2b781a902be03dc873839121de0d3400185cf02d61e9c07c85010b32170445688b512d20edc30c86e51ead0106020848d089a07d4129c3d7142d07d6020844d03a2101c4b080a3089237bc022812500520c141708e4f097e222c3e981f5045e094c141831702ca0d4647e8a0486430d6c77a416582ca0c3a18bd1e10b2214e41258669115d0c3e7888e0f1ab63c8c209806917110596053830f03f2260c0b281711d850c3e33b867306b63fd20fac2cd0ea20b8415d81f3077d07461c184bf11161f4c51d918b1399025e03584be80830b34014934b05c21d4472784b3093e17742e186b305061f1c03a8041012e07cc15d825303f20524334844d02be201c1c140978ce614d429c8537040e110c15a847d012e0e8a0afc2cd26961acc2e182830f8e01d42ee81490ea20b8425f806b035207e40f981d102bd06a633985390b1501ae44587d311123e3c51d918b13a6275c3fb89c6808300a4166934b0d6605241e2866d0cce01048368b4d147612fc44587d30097462c4e4404180520524333866d07d60f14166934b0d66170c14187c700ea147434785dd093e101c4b082e11c9e029c22484b3084e18d43a88759097e2224800804b1fda07fc22182bb04a601ac041804122fe030e0368a0280d70fdc25f888b10b222247c7836f262a0be40d484bf11162164035816b018616fa0d4c48d082a28b451487f713f5030e25f888f0fa2030c8bf8069237e214c3fe84c5223606a4439406b891a1054190404b8a8e0c5c21d8361077500a63cf8029009a012c035810d8e2e0f241f8810c80d70b3424f876f0d66170c3b885d100ea051c38b875105c201ac02b87e307fa0e747ca818304a60aec0cd81f503e602742a380f7069a2e0a02bc7171ee63b34793826700ad01ae35985c30ba201d40a382cd0ea20b841f983fd073a060c12982bb06a207d42a3404b843e1e7c2e4821f00521e7c44d82cd0ea20b8424f87710ede1acc0358525009602c405980f501c20e341c4830f05761aa41298044861f07fc710404b843e012a035c79f059a127c3b786b30ee200a40268717113601ac07a80e1070a04367938e611ee609a402b40e1859a1d445f9848312923d82035c21f0052012e38b804d05c20c3c3cf821f00ed00a63cf84270966101c3ab80290b8e0574130811d0d8a11341f987e31e4e38647308d830006032402580f900d603842a787df008240c43d48dd1010e04322e4c3c92515171e10f879f01d211343f140e9889a03a221fc3c5087e1f8a02bc4df0dba015c50044df95a646144fe4293850608ac26f8293025e158c7fd40eb891a461c07545c389a6135438845bf9dae352c0b88ef08803126c1858573084a10040974299859a226c5e893250382409414c45b3a1e609722c4d30f099915de2f688268aeb1b041858aaf08a20fcc2b5457386162abc46e437d8d7e0df22abc78f24290df61be80ff014915460a38575030914ce81490a889f31abc12a84f88a5b3dec7ae842f1cc513ee78184fb1aa9082610482050a66158a292c3d507ae27421bec6bf0d5e1ccc1be4521818e01d2206c2e101ee103423c8351069a0e7a283c605175913e6813858889d30b8415a86890761131e33086550a42067410544b991163e443ad83d71421120616685dd2696127c36286b305061f1c33985710a4111768048a188043058c8818020858b0b1424680ec886b3dcc20cce61085e3d62206c14500c10ff62bb858100e90c3e806830f04110fbe44587d311123e3c246917b22322b544208afc877f0b8415d81ff04950ec615a822f01fe081a1d6c9c71082275a083c2e121ae041c12d439d828e15dc0c2438387ae0e0a1cad1191d66278a1c1c9cf13950df607f927c86e7080c993929a86cb02cc05882e1030e0d940c24371828e3e521b2c1ff023a1aa21a3c9b5146d0c861d68aa2861f08147ea8fd30a7a158a0e1c1c3263d0bae0cd9058858f0f54519918515f10a9626b84d30e3903ce952921901e628aa14ec54d146909ee7fd807484f304bc1d0425f89520f3c2df4229944a288c4a08a1c844f15cc5ca422593b60b1c503420d861e19da0f3c915170d0176419805c81a70fe4069869506061ebc47286ef09a107862ad86e305161cba0c9c7d306f60dc4077829d107105261669318805f0f5c4f2400180022bfc01789e5161e12241f08149163a07840c9801304d601345818857136507860a48b1d095227940178b0f07c2122458c81930026013425b888911163e3c3e989132111064e0a48b1d095227940178b0f07c2460c55e414993ca00bc587808f07c24bc48bf402f93ca00bc0a48b1d0952461455e826b0f8626945814149805e279424683731636064c3e184e9094a2c5c1f48148832727948c28abc805f00bc58d82c9163227942469185157a1f0c2528f831282222c4478b110fa63e4442d91191cde473c041868f0b56) (ReplayFast.packedGroup 6 0x123425d816b11123e3c22b902d0172030c8f08077043e43fc48f40c38e8e47f40b140b98f3a18e403683a10cc6192487280b912f6280a05cc3d702c901b61e2847f21ca029c061917f00da01ae0358841172501ae0468acc80c33e447378b9080430104010844f009a00a4035844f08ae1d0c02f80b900c205140c140b98d821afc1708255204e13e415d90d70aa2066c10a81f3013a0fcc98f90e701ed01ae227804d001a0474030c4570e821d0c39b902d030e08543f183f308690086020848d089e013425380610d7e04ac3a087430e6e12ec0b580211fda14b42d08f331c8e10bc78d406180821afc36082b7001a113c253804d0052123434782e108ae1d043a18737097640b4296806b004a055c0228255204e13e415d8061040207fc2a3406185c203dc23c846f00c20ebc03b406b85f243cc0d4806b0b42358c0b78e8680d7222c3e988891f1e0eb48c58a4080c3087c1f981c321cd0106020802905c201ac1308149009a1c5c2538057261e114c428825d0b12047c0a3848d00c2066c05c80cf0fc612f2030c09d004e1d5c0a2806108f20614843821509ba15da0a3c17b02ee082202bc7170f36013424684a7097622247c7888b0fa6051c180825d08b2161c1ae817700ae0b1c1eb82250a990526203896081730bac04180b8819f085449b40b9891a02e2035c0cf09364c3c014804100d6129c02684230292114c25f848d0172020c5f285890eae0bac23c8027074a0e7c0a2864b07e5033e014804100d6129c0268159010611640af81ad016202cc26686cd019e11c423e868317020d5a0d6c2e101ee0bac23b846f081a256a0afc11d12fd056624684bb0173222c3e983ef072901ae17084b31c9e101c22489610b2a2c1c08e844d1d16110c238847d080a1b2c28885171d4e0e940c1907d030d010605c806b078a0104014825d21e60564987849b0ad6109455784770ead056687984a70e2e01343cd848d08b212ec444888b1f1e1f4c0a3830106aa4a7c1d090f900ed02e603580410052101c4b0848d078a0f5c12e8aaf094e43cc1d084bb0b56222c7c88a13239e0a72035c04100521e6c0358449009a112438b845309364c3c2d980b901d2109423b8757001a15cc816866500ed01ae02080290f361234035804d094e12f4444888b1f1e1f4c0a3871708b203a41ae8300828f0d1c42084de80d700a402082e10966393c203896101661e6c22684bf04ba222c87981250fa63e4403581471c42058c87f8317043d051e7f681590a72150c18080250886179c5ea4041805201040a384a702930f14347842307ae123425d888b09721f4c2d58148828f01041e2868f00521e6c2468b07028e013425381f50976057c0d488891116223425c82f91f1e1f4c3da85ab051605261d080830729051e1708e4f01034a6c22680810705010602086b50d9200a4987844902920a0c02684a7028e1c5c24d879b08a6108c25f80e9035a003474a8757025611e424a83af0f7d06b638b804d0f360b8481680770cd6058c01281f901ee11e41d7815781060fbc5014149809a1e6c05c4147891a05ac25e40b98e2e114c1f980e8808300a43cd8595008202e402680e907d61162074c0571ee63fb420c40b980522c1c3cd82e11c9e025e94d844d012e02068478162808300a43cd821f0082025c583845905c238840ac929b1d2a070c07b846f099d0106014879b043e03a2014c2cd005208ac8338151020d00a601480410172028c04082e10f2a08542c2856108ae11bc1f6820d01ed020635d8261267608b43ab846f1fa2070481286bb04c24cec99b82b5045a17bc7b484cd0b3e020207ccba110822d7a05cc0290d760b349a580b908ae1f8a05cc02908aa0b3401486bb0aba17442e1849f26962654020826108ae0fcc87184bf111620342d5826105c21d144c0825d056a08bc116810900ea13343ab814708f2083c1cf85f723f6020c2c78529035a2baa032c507174d0106014844f017201042ce848d009a129425e88891f1e0eb435d80650f2a485499d85cb0bae08bc03a856d02ae058a032c21f07e2115c125825d00ca0c8476c404187ae0102070c4a5091a12f4444888b1f1e1f4c5b0884106b5010605c80290d761c7c020890d0f2a158490a933b08ae172c73b85d7045e0fb403a8f470ada055c7b28ecd0656360a020c4bf0172028c01486bb089e087c1f8829911161f4c22b83811bde073c3a28529008102e601486bb089e013416682e1132a4d2c24f85c32676157410f82b5045e08b4300853301ea13342ba825d01c243cc1c284570e8a489c3f1852911161f4c501804180820c841874041a31628f2014c029008203e40268717094a052424680b909760f5c1a640b98052010407c871707360524246804d094a12f405c834c873708541708bd10d8e098442892370bae162415a8802817300a402080f90e2e0524051839b042a0b343a884590172161c1b2439b842a0b343a882e107da161c1ce83650b8a1f5c2634149842a0b340a4934b0b86177424086b305060fac33387c70702468c25140f9842a0b343a882e10966393c20387570166098499584610d660ad41b2906d028e080c226839b0ff605fc221847d0b51010607c859d01f201040268305097d0e3629481e6860b222c3e988891f1e12941a6830506b71a7c5d0434d91161f4c1a8428b894a))))) (q (q (q (ReplayFast.packedGroup 6 0x100424683ed00ad0186014822b246a43cc00792090032419c10180a50f42008c387804d094a012c15e80b30056029c246845909760d7c02fc88b111e0f141f587d30fa200ee252803b0f0a017c07989e080bf023c060403b894a0d44493920d044d00a60078019004612d41709209005200ec02f82610d021c643ea837080bf008c9489209016602c426686cd0b12431447b871901fe0aac99480a5042a1e8201dc449029204741308ff90a06408c92b4029801e006401192090166029c25a82e106e600a412e84950d0200ec01592910e323fe407f93290faa4c3c2118453014a087c40384cd008a19b41c180830a5202ea01dd20906e6008c22684490e1611048478ff9100e145c01d806507e500a60078019004612d4170805f252200a49bc87d525b21c9437392c326ad00a602f804d094a003c90480b3005643cc94e80190046018496c806b08a600a433686630742123402b4029801e48241b98b4d091a12ec014888a80d74a4422c8ff906be4b0c032c2e926ad0186007801900be0134252920906e61e840b1824e80bf43cc007920906e6006401182e1089a0524382870b0882049424680ff00ea158c2c880a5040e1e843368dd300af0c8c020859d0a5100ee1c1899a804712d4467921e8033003c3a982cd26360064025802304ae097424a822f0d8a03fc93e84e90d124d3c10f87970305008e00782cd0096006490487530076008a025c22b120d00ee16680b301620b8408e85890d9a1aa422c810703e60e72011c00f0032013498d82cd241202cc05884b505c20dcc10f80230d8a489c9bc888b169a00a63e9804b1475008e3a982e12586096c3548125076100868c589d280334c6c166920905c23e240ad8449089a0524051853f1bde011401d812506e6087c2c983b1020e1c2c3138546801f00641159235001e12348338703201a129c170891d21921b5c22b873711921cf439d84bb21d643cc444888b057a00947c787d300ae008428a802303f207ec07b866f08de11e407783f507d9008e33886790bee0f141988aed2306286a010c29303cd003e014879b003208ac833815121921b5c91a802321d6097415e82ad21e6017c253900d0e26135c272812b001e2abc010858d23c2114c1ae848d097622244458f8f1f2201841d084a106da13b407a80650ca6167426c40658f3619d40e785f70662284a030c5ab0cbe1d7c0e78a1080430064014879b004608ac91a825d20ce054486490f300be1c4c26b812b155e003c34384e5201a129c87582ad057a4b0c170802100c21004212845307da307c2378679256e19ba030d00d0f361c4c27284d7094e1b5c246845909760d7c44583c507d61f4c7c884a106da307c27680f51172347403281fb1bf201845eb872709963dda032c79b0ce217142fb884b1425008600c8aaf00521e6c115906702a2432436b923505c2087c01085ed0c5210fc2b9820b097e1234053888911163e3c3e9824f1dca01941a38777145e239c5724065891a1e6c07680610e4e3d247bb841300c901866c681711ef1017e12e822b20ce054491a90c905c2393c22681490e12110410181f9024a164403a80250b9a015e3f183f31e4e3d1c7308e191ee2032403740238456419c0a8923521921a0442a887f089a05242248441040607e48478ff90a22145c0928671004a13ec3f183f31df22a3200cc06100ae008c1308149094e013400c848d08ae115425d83ed1bde4cdc96188891f1e01dc02f8f711e8e386420980e080bf129c25d888b1f22115c02f802909d61e7431c92f9070202e4294820306ca19cc15e85ab0ebe2e4202bc02304c20524026801900520b843cd871700ae043412e88510b124b0c08f80ce80c30064014806b094e1b04347848d08ae1d043a184bb07da37bc445844700c101ae014879b0046006424680a30076013438b84a7021a12ec10a88891f1e01ac2b8858707da421c03b843480d700a43cd80230032028c0c3800504aa0d942e2834c8077112422681491bde2f92011c06d003200ec22784a7009a1154246845709760fb46f792c311123e3c03b80e1010201ac3a28f7100463d1a040c2e1205a3fb4843853d0166083a03bc6d107ae21041ed406b81460384294878700d6280a036c0190076129c22a86bf091a115c3a0874309760fb418684470083222c3e981e6807700ec014879b00321234051825d004201dc1f6806d008204940a44077891a113402684a7060a12ea036c3ed03a2094c7938d83062e05c47b240218be2008201dc0290f360064170803b0082393c2248b070102025a020c04d0e2e1674074403b878a0fb425f844d060a0132010c3c907e2087c7b581cf0b710066010801904c2010422784a706de00a422b8455091a4cdc25d8e2700da01dc3f183f31ee23c9c70c8e611e8e03240e28ffd007501de02687db042a16148168551004a1d1c86384cd004e055c175406da66e13ac39d879d0aa201b403b80b9099a41ac063827881730b8407b80cf08ee069203bc6610caa1efc7fd852080db0ad41558980803301dc010825d21e6454403680191d2a03943ab406d80820084227845700ee097409584d3210e0a9488192af22a243cc253802908aa123425d88891f1e01340b582e1258601b405c8391253a03da03bc04108aa0084227802905c200349618aaf04ba43cc092804d094e) (ReplayFast.packedGroup 6 0x1847b580a5016216e414a8cfd133e073c21080a1007e405a014c0512412005425a875300ee1274014884d0f2216ec052921f0bae14ec4cf84ec805300a4000801500ee114c1f6800f0792086c76c802d1d12108c33d8002805b014403b8449002a114c1f6804d079200a410d80c905da3a8c02084be805301dc24e8051089211542299209002a4c6c014802d014a059c29d862504060aa449c85ef24364a42016c07700a20054904845308aa12d4224802926360f2405880a3093a0fb43a9800f1f4200b4744841b0846000c241836d09aa4d3c2cf867f0ee60aa491a821f1df21d542738a44805b01dc224845500a24824059802b002a0f24051845307da12fc44587d3009642dc2668045005a143c1c6402d802a00b2025d291005b03840f34029a6360f241f6921f24fa189c312820319fa0934080824b0b2640fc17b401580ee112402583d7005a003c00a82d10096014417284b50ea601dc904845308aa1cac404906b00c2013c035811d05d21c34383812f015e003c168849b11ba0e94488874f033e061c13b8b4d0051013e24d921f24fa195c32a86490c9e0eac374813f09ce013c51d406184360fcc3d08efe805b003c00a82d10096014403b849b096a1d4c9048455004612fc44587d3005a3a24185830908361334241840306d20ad434487970306201c01d9255147500b6028800f00ee005422a8023241202cc02584bf111e1f4422982e5005600b431180a705a21d4c03080cf012e003c9489069070e15aa067c16d22520302030c051001e01dc00a845500464824059804b08a612d4172802b005a4b6431182d10ea60ba40308097821a241a030c0a7001e4a44834838701e500b601181dd07e61e840528f271eb2360c70c853b19fa080c01681cf02fa3b3483585930a6238e41858568802b012c1eb807700a203b400780150002086c076920908a620241f98ed920d63bfc7058241048a1ba43b18efa802b014403082ed00ee03b400a804b096a1d4c22983f3012e12fc44587d3019e1974386823507424c1c080847d0715033e94880e123162b62030c07700a203b4030804d00ee014493e80ed019d01ae1728753241211543958809023a41ac4c4404b80ee012c22983a88097041c02880e905da003c06f82d1009a129417284b50ea601dc904845308aa01ac395880920d604743868707131204bc174804b015e2372025c48d096e22343da888b1f221b5c34789110e9e39bc22e8187146a012c4ea411da69e0e9c69e4107801e014402680df096a03a4176806b00be188c168848d094a0b943a98077096e222c3e9833f0106041c4c4890705d2043615a87f4820f1234028804d094a12dc44587d3001e037c25a80e905da01ac02f80772412222419f80832002029c22992d905a2126c3a9934f252241a4079856b1d120c2c20d87570906100c1b082b50d121e5c1dd816103060c644e540f38cc21e0c46e406b891a129403b845308aa12dc1f987a1111601ac7938f591d4a0c6450c40e981be0134252805124fa17dc90f848d00ee482422a84b7014e008c3d088891012192432a900120d6255441740df80a201dc076806100ee01440768015091a013425280df2412029c25e8889111e204c45e80e9043627945078a0d0c1207bc7dc864302624c8c4e440ed8bba16ea074d31b05da005424d84b50ea6114c1f9809701d219743868235192e040491840e9a522038450140978616106c90384230eae025c2ae40e18a9e19fc29440df80a201dc90f927d0f22033e9048cfd0193114c4d083f31dde3bf42178e3c80a301dc02889b8818f1f4c4458f8281871bfc25e405180a20f5c24684a500a212f444587d3111221d48008f8f018e01dc00780c315821f3c41e80d100660214574884115ca1b7449f84a508a62b6421b831911ca11a41dd80ab0015031e4d6805193b6014403b83cf010f114c5014051942612342528077001e12f4444888b1f1e21d43e9884113da0b14759803301a2021c4848455141e1b742298a03063210dc21884690f7a0144005c00b01bd030e22a807681770f5c0ba40978552100a03bc07715ba01dc8c28a0680ef01dc04b80b9089e283c8c28ae48173208c3e9888b1092228a03bc04d094a489c44587d3104601da04bc00f13da02068c28ac080ef003c4f69189158101be41189f3245e2b22035c00f00d605d4807406d87aa1814425406b93e227bc44289d8801f08e4007800080cb0b5c1e3406188a61f8a02fc79322cd00a68c28a3a804300845234019965e167425d852911162e4456c8a89170d003e00c800f00ae482412e922500524aec20785570c4a3e6202bc6af06f900a60078019244a02cc22785232576115c026802b03fa080c3f183f3094a2d340c28029007614a480490f32601012e2af8728807729248c289d48053272c8c48a3c8033003c90480a7096a1d4c00c802300521c3c11590670096080c0fc82bd014a00ec12e80570d92108c210858908960da4051804480af1e8402684a5091a116442185030976017c339403b8032003c90480290456419c10180a50f42008c387804d094a012c15e92350e1a029c02b8ea70cb6112c2c8823508a6123425d888b111e1f4c3e8803b07ae0bfc1144057801e00a40258255045648d487980192412419c10180a50f4202cc011870f00561c3403084530b12)) (q (ReplayFast.packedGroup 6 0x1c2538b4313da0fa45a384b512a60b8c03c926f1662026422a8b3c8133129c1fc80d3063e037421940798f421a9c3c5882708a617dc1b084ef167101c60038439167500b600384b51686013c4f683e900e2103c5a284a7091a00b425e85e91256381c447888d046a1a1434787d10f6a02649788078813303fc03a850524762cc47f18a5080f3381c2f482cf032a146431881d880e3001c5a189ed07d212d40278753016e2cec59f8489002a129425e8061059e222444583f1011e1f4c42e80932222224459e85ab05f2064c24e83f70ee6120c361920908a6267c0598b39205a038493e404f800e000200dc4a5125d001e027800708f6005491292b30bfa00c43c9921f0dae033c16085db222e17dc3e184a5091a01c4025801b08ce115453b8b61172a0514499401b802a1f0c00380cf08aa006a038ca1116362dac0998a80809f00543e18007047201840388079013211540274099800e115400a87c300e2012c11c800700c20b0424684a50026006c4ba83d712663bac444888b0b6a16b480087d31f223a943e7883d0eba035406880850d2e0c0c90480a701660f0401585f70c6e1ce478c40798582123438f8455002a1f0c252804f003604741f48933015a18247758889111e25943f285b51026400445e808b03de0f040b4864280e308e4003801500c21154004406185ca1e3c3dc82cf026a487c37a80da8043026403c80e6803728440258a06800f0184003807101da006c5078bc1002a12341f487c30bd2381c2528021097901c600d803b816e0134252848d141e00ec5ce4061803600de5d48015104600dc3e1402988a62c3200dc061000e006c076848d002a1f0c2f48e071f06008644587d3107a020c093401b800e018424e801b05de005200dc0610042263c25f888b0fa6006c46b8b9a803702dc026898f097e222c3e9888f0fa222248008813002a00a41469209014e0fc403880b9016600ac0b3801b063229d41088eee805302dc026898f097e222c3e9888f0fa2059405c83f1016e013490480a7016600ac01481678182114c9094165897e22244098071802a068403840b985822f6a044c8d716bd008605b804d00c2001c502848d141a3e0c00a88891116223c44690010fa6217445e87b50f9e20f4044802113ea0a2405c4021894a482401080a71162279205cca05091a20f404487cf200212740da82cf05820f7c05b804d047202e45ed8375004227d405886e30ba61df2010c36307be242425292090366029c4e487bd00420c7c4b640b9a002129490480a711610186003806102c2123411c8f8311161f4c022801507d20b3c05c873f0b3902e605c8ba680c305840038239097e222c3e98045002a0b3c030873f02c901860038239097e222c3e98015059e22343da8427091a059c2f48e070d1e0ed48c880611c0e17a424f82cf0b2e18b493e86e7089648242f2851920c2016c90d8183056a087418a4167847212fc44587d302ca01120b1c6a502c5059605c88d7172902de009801480c3065416080b901de2e9c041860303ae084453b40459352281a003c045002a004c026804b117e1294161848b1752283c4c88467173a0f5c499888b111e1f4c7c8885b0f9e03bc229875f0eba03540418085171e16ac347831911ba0be41a2834301a202dc003806913461e8c0304045808a0052039c403099a026c1e1404580260134508848d1f06222443a80731636008c36b83d7008a114c5c8831911ca11a449e920880e71234009804d14223e0c4448875200212940228453172202b4039416381c6050c17941618f86005206dc4b501b501c6056860900e203ec0f740a181421ab20afc1c72495056e244911109fe13020acc08d05e9055e4638b1082ab231c5d6414982aa03da0a3cf8b1079048e2bd83eb0245051626a84d31112222c41287d3028a010407784db0bfd04ce0a281331052205c05681ee828b0a1c4ac412b85523ab2074c0e917921b8c5b6412587f2035c1bb87dc823f0bb490f400997862eac0048b46823b000443c8b10822b2f2c5e28513174104361ef8e6c820f1dd408a40fd8582211a079c2b50e0103a621388868143306c05040df8bb2159a067c79501f903260008b008187068400a40b1819a060204cc099032d02be167829a81430ad434440978c0a1a8a040c3e1230101de1468ad080d7235491340619142246a027c04f174d014612481aa809f2f0c025c2d3244d01165d580b9178d00262468009104501060008823162100ee1f080c2805b003c040402986320f3c78b40218ab60a3439787310dc217ec34985af0c7d006624f873b0e6e32ac37c876a802b01dc0288753096a0054904845300422024014859d003100a620f841b0622120c26a846a8033005403b845308aa01441f68029091a112402684a5096e222c3e99209005a00ec0f382ed00323a8a01dc48d094a12dc44587d307da12d43a9921f24fa193c3c6899f03ce20c42944021802a167400a8029091a003c1688051241202c403b845308aa12d401692d90046112402684a507da1d4c25b888b0fa63e440208e89083e106c241836d269e169c3bf827702c200ec01088bf100a2952020c0150052014403b8449009a1294904845500460bb4229802d0032123425284b711161f4c1f68ea303cd00661f68725003100b61f684b50ea6003c1e485f10f42) (q (ReplayFast.packedGroup 6 0x4c170801516da058431d87170f3e2f2407488351ee62a0c22c835d042248fa00ac2cb04d6498c8648c1b26d1002e3a8823100e100260048029006e00bc01d80150002084c0b082e1091a129400584c11112222c7c78875179e21041548b3104fe115436b801d167900ee00480c302c200a401b802f03ee0b2424686350016254c5a286dd07ae05341238973109500de0058b47091a05840638001002a00243e280830de200a42468161001603bc5a28297063900260058b43005200dc01781f705920584252801509160024005800107d23bac25e8b3b0b562224445888f1f1e1f4c7c8885b108244647378b3101061a3c85b845311ba2ce417c830b0692010c5284037801600a40178b4702c2129400a848d0012002c03c8137097a222444590011f1e05842528015091a002c03c8137168622ac59d40098012122c01484a90976222c3e982c9029a379c7c88e6f00162cf420891a10b36250427e88891f1e05844208b4301762cf434a848b0eb2254c353806d00961bac1398290805f002c4f64009805200dc00a8007001200bc03d4037891a12a425d888b10ba1f4c444800b008a2cf40498b3a8053002c0038b4880370b5c37683e91cd9002e00d800b0052058491388891f1e00dc420803b117e11545b4403b82c2489c4448f8f006e21045b5403782c200dc45f8455000e2f2201bc007179500a600d84550052006c2468161244e222c3e9883d01063e440008015032a42dc16082db006e053445f8e6f0b5600ec34788dd061613344be80f7029e11e4873820f040a196441340378052006c005803702c2489c447885b11123e3c00a8001178e224c22985f71722038c1f2807d150100de0b08455142222fc5074029803611540058161000e2f2400388bf1795002e00d80290016000400a816100661234913888911163e3c3e98841107a020c3e28079011100ce0b084a9091a12ec4448f8f108227d2005c0290036000400a848d02c2489c44587d3107a020c3e287cf01a200cc0038037010a002c22a879e8017005403c8001059e098c24e876f1fe21ac44a2815107920fc47308ecd00aa03ec005403788aa0054000848d02c2489c44587d3107a020c3e2807911123e3c0b0803b0b622832014c01b000200542468161244e222c3e9883d01061f14252807900bd006e246801b008212a425d888911163e3c3e98161104621045b0401b802a00a42468041095212ec44587d3107a020c0b0842710460b047c8800105b6006c4c68bab029a3a943f485ab006e0f5c0258213071e08ec34682a921ee486c13f83a1201a1cf41f5834b137d012e003879d23ba3c9a020c029000e26aa014c0290952006c0008007002a01ec24684bb11161f4c41e80830f8a00be065879e805305842468007094a12ec44587d30765006e0b0801b091a12a425d888b0fa6011403580808037015c0b0400182c200540258041003601dc00089e5091a1304444888b111a3e3c80088750fa61ed441e87cf005202140508319091a279405b802f129a1294003804f1c0e21ec34786dd137a1ca421886110c16155423483fb09a2240c055896c8083012c03b804113c9006e03b8001010e005402e801b00ee0004703868f02ad017602e8077000202de3908b0e803700bc58d801b1621017603b8001000e01ac59540418082017403b801500f20004050cb1b117e115458c405d891a0172020c04101420582020c077091a12a41f484bd11161f4c02040a180ee00040358b2880bb12a403b800100ba12f444587d30171021e03b800100d627a203bc0771296012a03bc04b000201dc246825f010d02063908b9480f3001c4a14077802a1f0c0358a0680e74004306404b800201cc00a87c3117e012c0038bc908aa2eb202fc00700bd01ce0398079002a1f0c2528001000e2f2c509848d059e17a403d8e0711be1a3c0ed8bc9244e2224445888d130e400443a87d30f6a20f40418de51726268c18c8077120617dc54184690baa085c218810103ae1b5c4b180e880f3000400a87c3000e2f2c461815480e7001c00a87c3094a000402fca13000e362c5d0848d010220f202bc4a5000e2eb46c580d701d5013e4d78014805b049c7034007805a001c027800f0596004c4ae8000809f001c016800126362d1c24584b500be2d1431180150f86004c109929512ba27b425282a9057a119c4a083d716762cf480485e10d1e01ca016c753009e0b8c016800f1d6a0b2c0ca801300e2015c03c804f005a003c3e180a1244e222444587d310ba28345cd848d011e024c93a8799174d015e25a91cb00ad02860ca82e3096a1d4c75a85e9133a1d5a03cc753009e00b400782e31d6a01c40098195059612d48e5807900af028402b88cc81431e8401180a52522041203cc02d009e003c0ca82cb05c6472c3a993591d6a01c400982af00f202dc2f485c3133a03fc26680a124f902de00787c30792489c444888b111e22343e9885d117a1ed405b80cf01a62e744db809322221e645d440d3801e1f0c371883514ea023c049815b0f3229da067ca0f03c2272205bc9f516be2da452f8093120a191203cc2cb022e48ec4a2876880e30b2c436822b217e4494090402d800e00b45a38b43009e27b41f48071094e24cc2a0888911162b0480088750fa63e443e184c9223239bc6f385ab0b6a16b4041808b010a) (ReplayFast.packedGroup 6 0x24403b8045092e014406b80ab0076069c2298455006e152c042403b807637c4408403b83420dbc05180450122367404c849700a2035c055811d00ee0c9430985ab01163eac0428453006e00ec2af866b1b45014615f805101e10266048836f0342001c00980a30176011404c8d93000e024412280d71b4a02ac35c808b130a184a04cc077034e115404c80d7015504760d080770122087c04381590b7a04a46d940bb8026020204ac08d012a02ea08cc52b0fc1045e03682d900d504563538ee0821b020405c80ab11a60212025c79b0095041e2f18474820b02040558879011501ce061808d020a01b41ec80ad0182239c3e5845f08b601ca082c105009a030c04683d9020e02ac0869209014e030447387cb08be40044818453006d043608380ab018618d422a80da820f04140268635000a030c927808b011a004c04082bf0342123c91780850fce1fb43c78f8f101e01ac80d90971f8602e415086d7035645a4022410585c2030c72780a707b2239c22484930155040606183d90c6a001401b83f30cfe21c207dc33725ed03e607c852903c60bc207cc52901f20cf41978d7281f335a419b8f3681d7406c05c40999b3236540b88d0c80a31fb43f5880f10420142020c0930dbe026200ec36b035d001e0748007010a003c020808101d6013424780ab01f2007491a9169010e006c154816300f20d3c04489170f5503e6042800701d2003c040804101d6013424780ab0582030c07d87070e1a04043c080f9000a219416f861b0fa6022c4b8920d24aa44640448079010604bc10b81b6820303a400380fb0e1a01b4042800f0102010490480eb009a123c05580a70582030c0528105010e006c0858089020e04047038079011a062c1ec8e668217023c24b83e3028d041e24e84b50ef20da47d388db055610742ae41058582034434e8e6f11e623b403c87ef042e483488c80890106264c033844a81f3001c074800f241203ac02680f9014e020416080c30bee1e04002861b05da25c43ec82e7006e048c04440fb80da03a40039209014e49f414085f7026203ec93e85f7010a003c040920901d6013424780ab014e030c22980ff8fb200da07dc86b0f7607ba075ce4906f21c3c07583f7087a11344d040f9801e118c25580eb009903be68c807881d70204224804f039602aa074c00f01a5039e3cd8670800f030c00380130081001e06180070026034a003c0c301b6001c02bc2db0286085491a82b1046644f43b38282800f030c0358013010201b400382dd00d60b6404082c101b6015c05684af0c2e0b9c04480e71c0e4cb447a87d301d2208c36180aa81d3036c10b85e1064e03a426e862081d301ec70385e105ba01d42ea81990b460d4c32a8423260d039e0358085085a022a02bc085046609fc384804d00ae123c4bb80aa800f01b416c874d018601e4046818b000e4b3a071d087065209d2070c4550155000600081e881bb000445d40db80020c6a031c00100c50356000817281a700040de40d18002401a067c0012009032e0008ff6818f000455f40c38002282a05dc001143d02e60008b64816f00045ba40ab80022e92050c001164d02660008be2812700045f3408b80022ef2044c0011731021e0008bb8810b00045dd408180022d0203ec00115dd01e60008ae080ef000453d407180022c8a036c001162901ae0008bbe80cf176c0db405f892e0f2c1b183b9085211b202ec1c70501015e0008bbf177a37ac5dd405580022b845de8b9911c22c52027c00117762d043508ba4809700042fa81cc808b000457083131681010e6a38ed5067a3b62020c00117762d041468a7a807700045708a0b168229ec5cc810b07ba000a01bc001171900ce0008b1516ca2efc1bf8a7a805f1aac3b18029a4ba01d200ec62305c608540a184f70362081c38687670ac5006e3d08004802b183c3ae40138002019a007c001105500260008b76800f203408c40058002018c505400180360024000800f000a259c0ca821305c20b2c8e5923d0506082c6e485df091a004c00a8161094a001c2ce84bd11123e3c42080f916d607dc4fa401b801205842528001001e00144b3819504260b8416591cb247a0a0c1058dc90bbe123400386d1097a22247c78013002a284c07c84671795001600e81610036122c00282d711e1001600e801b000e002400780010eb21e7401481f70916065400982e1002a058425282cb16ce2d7c1f484c9097a16ac444888b133a3e3c3e98f91223239bc041868f03b2001475a875708de11e48738fc306b21b5c3a38106805300240078001032a004c17080150065006e00e8009001e00040ca801305c200540b0848d005200bc5e1801b16d500be014848d003a00240078001032a004c170801502c2129400389c1131e12f4444888b1f1e400442080f911562d9a014c48d003a00240078001032a004c170801502c2001c5068a1113ea270416b86ed021a281200ec01d09161d64004800f0002065400982e1002a058425282cb000e284c5e2899916da04541f484c9097a16ac2da85ad1112222c4ce88750fa63e446f391191cde020c045808503b2001475a875708f202644138bac803b1234004800f02c212940038bcb14262f144e083e91b1612f4447888d0fa21ed400e86bb25a62a0c4fc80c4803b00240078001000e2f1450983e9032a)))) (q (q (ReplayFast.packedGroup 6 0x32011c0e900b200ac011832d008600fc05982e10f1a1fec1c080510ce60ae41c48397087500ae02e86670c6a00340118059016603d403888451a8e3b6c19c8ed7088200aa038c7590f3501760118ee480971d64006402380b20854059832d018603a400e805d001e112402586a70bea0ba4392853f0046358202ec0c3003a03a4196902d00120ba439282fd004703ec0118f1680b318d4989800d0eb203a49048009801226ea01fced91a8e0cdc76b403b801e020402686dd03421d6431a800d01860cec055803b1d2a114c02b8037205a1b5403b8045126900ee02687590c6a003400780c300ae068401d8045011217746f281df006e369c18c8ed11b3d0096241807f01ed008e1a083371e31006631a8759001a4d3400c85df0bba172c2eb82dd00ba24740bf814b02a204a410c8022803300643ca803f0ec201c4204847324ba01d42b6866f082e01ec8e1844f08ae01741948025006d00fe3ca8071007e006402c8cab26320aa415382ab1ff601d40e3815f04fa052c10c405980321e5402c880b0cdd01663ca8071007e00642bc856d0b0a016403a40718d561bdc238876a80b3086416d819d0b5211cc3b58ff10e6a08fa01fc795269a006433a86710b06161401f81a7004615b42bc80190f2a063498c86ab055609ea011c0a30046030a01fc79500f60fb200cc7950eb218d400686fd269a00642b685850ca6016401f86f1015e1694319405980321e543a1818c807f030c0d380a30047017c0228d9c80331d6431a800d0f2a008c98c80190255008e3ca803f00b219e40488217042a1d6431a800d089e115c0f5934d0dfa17dc01186b7061a3a4407c80368047045c227804d08ae07ac3b5876d0e8e11bc24282a9054e1b5c81e921b01ee04c4053803701f20be4011807103de031a038d06f0192028409280708047205440b87d311f242cc01140918eb218d400680590f2a00fc33c8095043202440fd876d0552486a04ac7590c6a00343ca841708121cdc23782dd0502130c07b40598eb218d4006864d0bae172c0e385df0bba00fc3ca87470d56030c051805f0aa613c46d68db71b6236a46d78dab00b20cd471d403f8eb218d4006803f0f2a202c98c82a9054e1cdc13f403f88ae00fa048c6b7115100fe3ca818d07d900ce38d8cbe802b02e438f80c30026036c31a800d002a1a7404040158e3e030c06d8635001a004c04980170892013424c801500d5005e3ac80f0801b030c00980930066022404380c3001a00cc0488077002e084c01f4041815201aa01fc08f241a1fb43e8876500d9005e00680870186022c019801301aa02442ef801703aa36ac87b8edd1daa0dec044401781aa005c01f828f02a6187201fc0d50bbe0b3c87b803f0372443409681c91242135c26987950f221c547048ee31daa3b8420980408123004c037c07900760222019c0870186022c006801d802603542ee80b900de3edc2dd808500d61b7c2248717003a0364019406f810202e411180d50156043407e81030089007602281df1d09003604580c3010e01bc009800d003a4c6c048800908920432020c041016d0246006801d263603640498091026201e41708215000e02e40358081010a088c257808d05ae1dec78481f111f2062405587b7040a081c2298449014e17dc494803681270b040404091800e02e40358081044612bc16b9032803b003400385dd093e007410b82ef022e004c05c806b00da020411182c10e9a074c996401d80260244076810c801b16143ca80930726040c31e82a7132a177404d88091c9e0134006818302620252006c00d1d1200fc00e409b8b0a1e54049818d0726040c4ca916d030604c4227804d012b02e4035806d0dda3a7a00ecfe501ca0072049c5dd0f2a1614655818d0d56096203ec2711bad01be0618087011601bc22a80890156023c03087ed10be0bec22b803680df02e40448085023a023c03087e70fda3e3c42f92e50b5616ec693806a80cb02b4036405f811e025403e402d82920aea011c06f01250046061801324de001c011808b0dae02040c880848017021c03980c3000a01e4093875912560884008805f096a033c003808500ca002c90480810eae029c3d280ab0216022404d802c80cb049c02f8087018601cc03c8759000a033c00884b512561d441708013023a0e9c80180b1093a0ffc7038483133e482202fc011010e01cc03c81271256001406180db00be270470390030e66381c355849f11a217a4167892b050245a40a880f3109e01d202fc08700d60224061805f00c3004c46b808080bf1814257874d01861f9c3f88f8f2002406c3bb826f0172017c053823d00990046043807300f2049c3a880c305c2007c00882311d6a02e404083d900c212d4259806b01b60134302901b0dda23d43e9806501120fc404f808f1b9e3cb46e5406591be208c0554061810e01cc03c8127125608c405c80cd0ea2030c17080f7014e0184035806505ae022444e849f1039018604382e100e601e409380f7014e1d4475a80810462030c0308007010a0474080802d02160222016c0cb00590406170807300f203dc00882cf20b6138c48b927d08a60402093c0c30026006c22a81048243084c809411d80260432078c013020902661648013241a06fc040409180f201b47cd806a80a340a4815403b81020dbc0d080a30132) (ReplayFast.packedGroup 6 0x5c0054019803e030c002808708ae1d143a083d907e63bd47778d4d1df609b47054017818618d400c80170019006600780c3003200840158007010202ac035806d009e208c2db87e70546204c8ae402b8096030a010c057001e030c04080ab10461fac3f8882111de012c055800f0102035c0498007009e021412887e902120114147808a8033003c25a82e50ea618d4008800d0eb200843c9922508f6445c90f85fd00560354018801904024822015c635001e0044015800c80430474061401f9dae38dc217873b1dc5000e016850d0b0201640018179203a010a001c0690a1e00b402c80030a1a1424285857d0b02134c0ae801f1e3e3cfc7b38ec5007a37643f9881b00423a2c6bd8dfd0a36014402e8048804300b402c8509003e14342c08032803f01a402c802d0a1e1434285857d0b0200e47e992d10f020774010806100aa057400f809f0fe6099c297813a804315f401c92d103ba3f4c3ba80690f02143c01680590006143428585810afe134c279815d1f6a40ac010817d084e011c108807100ce1ffc400903110fa00d4089806f1e463914792852f0cfa09c437940719d623b247158ecb0e4609a40884067827204f42978f2504ca397a01cc50f005a0164001850d0a16160426984f302ba019c7458fb520560084213807100ea01446f98dff0072377203aceb11d923b1c715842b1d96149c13480be80a301446be8f210a3610ac7b640718ffe40c47f581a1022600d40378f231d623c846f98e450b3207940a0842b1e4901be1218e951b99019e287802d0a1a142c2c0815d00ce1ffc818801e80cf00b4286858102ba015403080671ea614ac8878e4c80cf227c69480671c9501a62be80048087010c774405580aa350200fc0030042007c6ec80619e223c5c0338d5a80bb1e047e940598afa16041f9403380663cfa02acebd00ce3afa021cd4d00ce3bba019cf5100ce35ea016c57d010e160403e401f803e3d546bf80671e8500860018f13007a359a00fc01f1e7201c46b6401f80ea017200dc3d9010d004600f802d0022006c0028087001e02040619209001601cc053821b02160b3c04480cb1c0e010c02680a1122e008405a805b050221dc2ea844a803f00b4008800f0102001c042801f009a1c3c25884490156208c3d287e70546088414f8813050a009e005806c803f00b4008801b001e020405090b7084e001404380c3000e48240058073014e202403680790216182404480cb1c0e0084013805b050221dc76f4011801e0204061802d000e021400880331c92013405082df0116392402680a5023e0264058808901be007c76b40338022003c040802d000e02143c880d10fd2041434e88e908921ed402684530e62016400f807701c63b5a008c00f010200b400380c3010a00443c880d10fd2041434e801d11d2085c3da8453012a01da008c0a50cb2194c30d85f7018600440328e49009a12ac0078081012600b405082e70112487c16f808b00ca392422589890612020c4b2811f06be0242016c02d08aa0d9c082402d8066030a008d31b00210066168802c8013115c00380c30012003c00c808900de023c02a82131db1006606183cd0111002606183eb0012023c0444009801e002406183eb00de0fac1e2801900ab003c06180890102019424b814680330fac06183c5003203043e687d300c2022200cc3eb0112029c109800f0012030c1f5801901aa043c17080a88033030c0078093241a1fc4477849704260654053800905b6048432a80af011602044408457010900261f5800900aa006400380c300be028c6d5866d1b81015622b800901860fac02a800907d6030c02f80a30b0e057431a81dd042a36c46dc86550cc21e6c6da8db30eea01a2014c06d002b02b404440098052030c10b8587030a115c00a80090bf900a605982170b0e4b8416e872b1012046c09f8185030e009c0d1814b01ea01fc05b802904662474475818f0376039a014c2b3005102ce06182170b0e0fac05992e1241206140988040816f19547728457000d02ce904845700290106044804100d902c630d8970815b219c03540698a3e13d4901901500d102a605181950ff10286042848f0155027e7a28f5700ce360202ecd7500ba35fa025c01901e1007607780848013015c31a800d002a12d496c8845010a0264044801d0012012c2224015802a021204ec00f0102001c04580f10fd21a7447487b50137114c04ac0590e6101a61968564806f01a401b409187a600da03ec3d1006d01ee1f3803680eb0cf401b4071866e00da033c333006d0176197803680b3157c01b40538ab200da017c6b7005d014602981188097085c0334043889e240201fc3c108ca0ef2019c0190f1e018a015c0810172225c0554023804600ac6ef82651bed00ae133807c804737546f4401f863200da00ec0c3002618d4011803707d6002400f84b5108a4a44003800d0eb2030c834801d08a61a9c791401d8c6a00343ac84530d4e36f405e8d60801318d404180090b5637b40064009804600dc2268009003a18d400fc04b0085007625a82ed108900260118037005600fc09180c30026034c00e8009006612d44229069003e114c08a401f896a21141f582130e4a114c1af83070732027400f91488087001c004403f8046113401b402b842a008c01b83eb0b0e19e4936863500e2)) (q (ReplayFast.packedGroup 4 0x227404b81ed1c0e23e41b0854902621ccc3db802f11b200fa001c087000601ac303874d01ba018c3cf800101720b5405d8223000a077411c809300ca00540f690351c0e04c40c486ab0e66063c11b872b0045000e0008009023a114c0048007010a12d4043807b0005002605d8063019e00244328063089e01343c781dd010e03c4032860908a203fa004cf9109220382001c00307e60022005c0eb010d00260298f1c800722cc00185928003004403580c30016021406d800f01020024000808b0fd2238c7c7932d00da015c04e80768013030c01480c30016003c04082c1011248343f687d1011e036c02b8009079a006403b4001801600042248085009a030c06d849d000e007c03c878901b21a3c328806c803f030c0468f9b007601b200cc0370189002e22a8000800b01cc03c4001802e030c00880db05ba2474002879d000208f407b804d08de11e4005862f004209fc0958281056a403400f814b043a006200fc01f0ee616a44d3401f800a1d1400f4021802e030c00880050e76036a00fc0c3010e041c4a283f10436017c05186ce8003005c061801101b6113c00b80c3001e004406d82dd123a00143ce804d0016045c000872b081603d400f82810dae02ac040806b104612b4323401f8ea2030c098805b016a009424f80408017) (q (ReplayFast.packedGroup 2 0x2040028085000618d4000800d0d3a02e40038093013239bc00e808911d223b410b85e110421fbc89d8d892231001e00280850102000c31a8077000200343f488e90f6a001c34e809b002d00160018455002d000e01381dd00c6021c002800101720b5400182e522f201ac06e86070036019431780150016) (ReplayFast.packedGroup 0 0xc30026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35960 : (runProg 6 (evenMask 217) (s35960,get4 s35960 0) p35960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h39 h64 h76 h79 h80 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1190,(R Z4848 u72 72),Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R (R Z5984 u24 24) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2793 39),(R Z7151 u64 64),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z244 u77 77),Z3738,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z5371 u32 32) u96 96),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),(R Z6404 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u113 Z2921 113),(R Z7517 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R Z5516 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6692,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3034,(R Z7674 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4532 u32 32) u96 96),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1948,(R Z5700 u112 112),Z1948,Z1948⟩,⟨Z2670,(R Z6861 u68 68),Z2670,Z2670⟩,⟨Z3242,(R Z7847 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z4872 u72 72),Z1254,Z1254⟩,⟨(R u108 Z2174 108),(R Z6056 u24 24),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2820,(R Z7312 u75 75),Z2820,Z2820⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1474 29),Z5399,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6472 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z2962,(R (R Z7567 u24 24) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z926,Z4260,Z926,Z926⟩,⟨Z1789,Z5550,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z6755 u68 68) u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3054,(R Z7708 u92 92),Z3054,Z3054⟩⟩,⟨⟨Z1095,Z4568,Z1095,Z1095⟩,⟨Z1973,(R (R Z5724 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6951,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,Z5320,Z1321,Z1321⟩,⟨(R u108 Z2223 108),(R (R Z6172 u74 74) u75 75),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7342 u24 24) u64 64) u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3831,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5432 u32 32) u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6536,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z2988,Z7599,Z2988,Z2988⟩⟩,⟨⟨Z962,(R (R Z4326 u32 32) u96 96),Z962,Z962⟩,⟨Z1837,(R (R (R Z5603 u32 32) u96 96) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6810 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u108 Z3090 108),Z7744,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z1133,(R Z4708 u112 112),Z1133,Z1133⟩,⟨(R u39 Z2002 39),(R (R Z5747 u32 32) u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2755,(R (R Z6991 u64 64) u92 92),Z2755,Z2755⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3677,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5353,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z6252 u75 75) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2880,(R (R Z7376 u64 64) u75 75),Z2880,Z2880⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3868,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5459 u32 32) u96 96) u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2513 113),Z6612,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3007,(R (R Z7640 u24 24) u92 92),Z3007,Z3007⟩⟩,⟨⟨Z992,(R (R Z4472 u32 32) u96 96),Z992,Z992⟩,⟨Z1871,(R (R Z5656 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2649,(R (R Z6836 u68 68) u92 92),Z2649,Z2649⟩,⟨Z3183,(R Z7796 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z1161,(R Z4810 u72 72),Z1161,Z1161⟩,⟨Z2045,(R Z5838 u112 112),Z2045,Z2045⟩,⟨Z2776,(R Z7084 u92 92),Z2776,Z2776⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1197,(R (R (R Z4853 u32 32) u72 72) u96 96),Z1197,Z1197⟩,⟨(R u109 Z2128 109),(R Z6000 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2797 39),(R (R (R Z7227 u24 24) u74 74) u92 92),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u14 Z256 14),Z3758,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1417,Z5376,Z1417,Z1417⟩,⟨(R u45 Z2331 45),Z6420,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R (R (R Z4005 u32 32) u72 72) u96 96),Z883,Z883⟩,⟨Z1755,Z5529,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6708 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3041,(R (R Z7684 u24 24) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z1042,(R (R (R Z4536 u32 32) u96 96) u112 112),Z1042,Z1042⟩,⟨Z1956,(R (R Z5710 u32 32) u96 96),Z1956,Z1956⟩,⟨Z2674,(R Z6876 u68 68),Z2674,Z2674⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨(R u29 Z1273 29),(R Z4886 u72 72),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2203,Z6072,Z2203,Z2203⟩,⟨(R Z2834 u103 103),(R Z7323 u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u39 Z304 39),Z3799,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u93 Z1485 93),(R Z5403 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z6488 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2970,(R Z7575 u24 24),Z2970,Z2970⟩⟩,⟨⟨Z931,Z4273,Z931,Z931⟩,⟨Z1815,Z5568,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z6771 u68 68) u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7718 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z1114,(R Z4602 u112 112),Z1114,Z1114⟩,⟨(R u39 Z1978 39),(R (R Z5735 u32 32) u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2731,(R Z6959 u24 24),Z2731,Z2731⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1328,Z5325,Z1328,Z1328⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6192 u74 74) u92 92),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2868,(R Z7353 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z3845,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5442,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2493 49),Z6556,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z2992,Z7609,Z2992,Z2992⟩⟩,⟨⟨Z970,Z4364,Z970,Z970⟩,⟨(R Z1844 u44 44),(R (R Z5607 u32 32) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,(R (R Z6819 u24 24) u68 68),Z2628,Z2628⟩,⟨Z3105,(R Z7758 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1138,(R (R (R Z4788 u32 32) u72 72) u96 96),Z1138,Z1138⟩,⟨(R u39 Z2032 39),(R (R Z5751 u32 32) u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2760,Z7011,Z2760,Z2760⟩,Z3373⟩⟩,⟨⟨⟨Z160,Z3686,Z160,Z160⟩,⟨Z1370,(R Z5358 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z6272 u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2884,(R (R Z7396 u64 64) u75 75),Z2884,Z2884⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3876,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5463 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3015,(R Z7644 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z999,Z4504,Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z5660 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2653,(R Z6842 u68 68),Z2653,Z2653⟩,⟨Z3201,Z7810,Z3201,Z3201⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4819 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2050,Z5851,Z2050,Z2050⟩,⟨Z2780,Z7105,Z2780,Z2780⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1228,(R (R (R Z4857 u32 32) u72 72) u96 96),Z1228,Z1228⟩,⟨Z2146,(R Z6020 u68 68),Z2146,Z2146⟩,⟨(R u39 Z2804 39),(R Z7248 u74 74),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨(R (R Z1436 u12 12) u32 32),Z5380,(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2947,Z7542,Z2947,Z2947⟩⟩,⟨⟨Z906,(R Z4016 u72 72),Z906,Z906⟩,⟨Z1761,(R (R Z5535 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z6723 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3045,(R Z7689 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4541 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1962,(R (R Z5715 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2678,(R Z6889 u24 24),Z2678,Z2678⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),(R Z4899 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u44 44),Z6092,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2838 u103 103),(R Z7328 u75 75),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1490 93),(R Z5411 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6500 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2978,(R Z7580 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z936,Z4288,Z936,Z936⟩,⟨Z1821,(R (R Z5587 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6797 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7731 u64 64) u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),Z4616,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1989 39),(R (R Z5739 u32 32) u96 96),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2742,(R Z6976 u24 24),Z2742,Z2742⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,(R (R Z5341 u32 32) u96 96),Z1333,Z1333⟩,⟨(R u108 Z2282 108),(R Z6212 u74 74),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2872,(R Z7365 u75 75),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z465 14),Z3855,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5449 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2505 49),Z6572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z2996,Z7625,Z2996,Z2996⟩⟩,⟨⟨Z980,(R (R Z4380 u32 32) u96 96),Z980,Z980⟩,⟨(R u108 Z1849 108),Z5623,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2639,(R (R Z6825 u24 24) u68 68),Z2639,Z2639⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7771,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1142,(R Z4795 u72 72),Z1142,Z1142⟩,⟨(R u39 Z2036 39),(R Z5779 u112 112),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2768,(R Z7015 u64 64),Z2768,Z2768⟩,Z3395⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3710,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1380,Z5362,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6288 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2888,Z7495,Z2888,Z2888⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3880,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5478,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6664,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3023,(R Z7654 u24 24),Z3023,Z3023⟩⟩,⟨⟨Z1009,(R (R Z4518 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1930,Z5668,Z1930,Z1930⟩,⟨Z2661,(R Z6848 u68 68),Z2661,Z2661⟩,⟨Z3208,(R Z7816 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z1175,(R Z4836 u72 72),Z1175,Z1175⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5866 u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2784,(R (R Z7117 u24 24) u64 64),Z2784,Z2784⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4866 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2159 u44 44),(R Z6036 u74 74),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2809,(R (R Z7271 u64 64) u74 74),Z2809,Z2809⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨(R u29 Z1469 29),Z5386,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6452 u24 24) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2957,Z7552,Z2957,Z2957⟩⟩,⟨⟨Z921,(R Z4036 u72 72),Z921,Z921⟩,⟨(R u39 Z1770 39),(R (R Z5539 u32 32) u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R (R Z6737 u68 68) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3049,(R Z7699 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4549 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,(R (R (R Z5720 u32 32) u96 96) u112 112),Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R Z6911 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z5314,Z1307,Z1307⟩,⟨Z2215,(R Z6124 u24 24),Z2215,Z2215⟩,⟨Z2843,(R (R Z7333 u24 24) u75 75),Z2843,Z2843⟩⟩,⟨⟨Z357,Z3826,Z357,Z357⟩,⟨(R u93 Z1497 93),Z5415,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6520 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z2984,(R Z7585 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z957,Z4304,Z957,Z957⟩,⟨Z1828,(R (R Z5598 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3083,Z7738,Z3083,Z3083⟩⟩,⟨⟨Z1127,Z4668,Z1127,Z1127⟩,⟨(R u39 Z1998 39),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2748,(R (R Z6981 u24 24) u64 64),Z2748,Z2748⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u92 92),(R Z5347 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u108 Z2289 108) u112 112),(R Z6228 u74 74),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z2876,(R (R Z7369 u64 64) u75 75),Z2876,Z2876⟩⟩,⟨⟨(R Z483 u12 12),Z3860,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z5454 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3000,(R (R Z7635 u24 24) u92 92),Z3000,Z3000⟩⟩,⟨⟨Z986,Z4436,Z986,Z986⟩,⟨Z1856,(R Z5645 u112 112),Z1856,Z1856⟩,⟨Z2645,(R (R Z6830 u68 68) u92 92),Z2645,Z2645⟩,⟨Z3158,(R Z7775 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1146,(R Z4800 u72 72),Z1146,Z1146⟩,⟨(R u39 Z2040 39),Z5799,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2772,(R Z7058 u75 75),Z2772,Z2772⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3721,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,(R (R Z5367 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6360 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2892,(R Z7506 u24 24),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3884,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3030,(R Z7663 u24 24),Z3030,Z3030⟩⟩,⟨⟨Z1022,(R (R Z4528 u32 32) u96 96),Z1022,Z1022⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2665,(R Z6857 u68 68),Z2665,Z2665⟩,⟨(R Z3233 u64 64),(R Z7841 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1180,(R Z4840 u72 72),Z1180,Z1180⟩,⟨(R u45 Z2084 45),(R (R Z5964 u68 68) u74 74),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2789,(R (R Z7127 u64 64) u92 92),Z2789,Z2789⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,(R (R (R Z4849 u32 32) u72 72) u96 96),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2794,(R Z7162 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5372 u32 32) u96 96),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6408 u92 92),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u113 Z2927 113),(R Z7519 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3992 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R (R Z5521 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z6696,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3035,(R (R Z7677 u24 24) u64 64),Z3035,Z3035⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R (R Z4533 u32 32) u96 96) u112 112),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1951,(R Z5701 u112 112),Z1951,Z1951⟩,⟨Z2671,(R (R Z6862 u64 64) u68 68),Z2671,Z2671⟩,⟨Z3245,(R Z7848 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R Z4873 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2176 108),(R Z6060 u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2822,(R (R Z7320 u24 24) u75 75),Z2822,Z2822⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3794,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1477 29),Z5400,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R Z6476 u24 24),Z2382,Z2382⟩,⟨Z2963,(R Z7570 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z927,Z4266,Z927,Z927⟩,⟨(R Z1812 u103 103),(R Z5554 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6756 u68 68) u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3056,(R Z7709 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z1101,Z4588,Z1101,Z1101⟩,⟨Z1974,(R (R Z5732 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6953,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z5322 u112 112),Z1322,Z1322⟩,⟨(R Z2241 u75 75),(R Z6180 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7344 u75 75) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3832,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6540,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z2989,Z7606,Z2989,Z2989⟩⟩,⟨⟨Z967,(R (R Z4328 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1839 u44 44),(R (R Z5604 u32 32) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2616 113),(R Z6812 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u108 Z3092 108),Z7745,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z1134,Z4712,Z1134,Z1134⟩,⟨(R u39 Z2003 39),(R (R Z5748 u32 32) u96 96),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2757,Z6993,Z2757,Z2757⟩,Z3355⟩⟩,⟨⟨⟨Z147,Z3680,Z147,Z147⟩,⟨Z1360,Z5354,Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R Z6256 u75 75),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2881,(R (R Z7387 u64 64) u75 75),Z2881,Z2881⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z3873,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u93 Z1594 93),(R (R Z5460 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6615,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3009,(R (R Z7641 u24 24) u92 92),Z3009,Z3009⟩⟩,⟨⟨Z993,Z4476,Z993,Z993⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5657 u32 32) u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2650,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2650,Z2650⟩,⟨Z3195,Z7804,Z3195,Z3195⟩⟩,⟨⟨Z1164,(R Z4811 u72 72),Z1164,Z1164⟩,⟨Z2046,(R Z5844 u112 112),Z2046,Z2046⟩,⟨Z2777,Z7087,Z2777,Z2777⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,(R (R (R (R Z4854 u32 32) u72 72) u96 96) u112 112),Z1198,Z1198⟩,⟨Z2133,(R Z6008 u68 68),Z2133,Z2133⟩,⟨(R u39 Z2801 39),(R (R Z7230 u24 24) u74 74),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u14 Z258 14),Z3759,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1422,(R Z5377 u112 112),Z1422,Z1422⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u113 Z2939 113),Z7531,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z894,(R (R (R Z4006 u32 32) u72 72) u96 96),Z894,Z894⟩,⟨Z1756,Z5531,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6712 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3042,(R (R Z7686 u24 24) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4537 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R (R Z5711 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2675,(R (R Z6880 u64 64) u68 68),Z2675,Z2675⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z4887 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z6080,Z2205,Z2205⟩,⟨Z2835,(R Z7324 u75 75),Z2835,Z2835⟩⟩,⟨⟨(R u39 Z307 39),Z3800,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 Z1486 93),Z5405,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6491 u24 24) u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z2973,(R Z7576 u24 24),Z2973,Z2973⟩⟩,⟨⟨Z932,Z4276,Z932,Z932⟩,⟨(R Z1817 u103 103),Z5571,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6793 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3074 u64 64),(R (R Z7722 u64 64) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4604 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1983 39),(R (R Z5736 u32 32) u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2734,(R (R Z6971 u24 24) u92 92),Z2734,Z2734⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1329,(R (R Z5329 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u108 Z2276 108),(R Z6196 u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2869,(R Z7354 u75 75),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z415 1),Z3849,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1531 93),(R (R Z5443 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z6560,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z2993,Z7610,Z2993,Z2993⟩⟩,⟨⟨Z971,Z4372,Z971,Z971⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨Z2633,(R (R Z6820 u24 24) u68 68),Z2633,Z2633⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7761,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1139,(R Z4789 u72 72),Z1139,Z1139⟩,⟨(R u39 Z2033 39),(R (R Z5752 u32 32) u96 96),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2762,Z7012,Z2762,Z2762⟩,Z3392⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3688,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1375,Z5359,Z1375,Z1375⟩,⟨(R u45 Z2309 45),(R Z6276 u75 75),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2885,(R Z7489 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3877,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6628 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3016,(R Z7646 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z1003,Z4512,Z1003,Z1003⟩,⟨(R u109 Z1906 109),(R (R Z5661 u32 32) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2654,(R Z6844 u68 68),Z2654,Z2654⟩,⟨Z3205,(R Z7811 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z1171 u24 24),(R Z4822 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2068,(R Z5854 u112 112),Z2068,Z2068⟩,⟨Z2781,(R (R Z7107 u24 24) u92 92),Z2781,Z2781⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1231,(R (R (R Z4858 u32 32) u72 72) u96 96),Z1231,Z1231⟩,⟨Z2156,(R Z6024 u68 68),Z2156,Z2156⟩,⟨Z2805,(R Z7249 u74 74),Z2805,Z2805⟩⟩,⟨⟨(R u14 Z265 14),Z3763,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1437 u12 12),Z5381,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6444,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2950,Z7543,Z2950,Z2950⟩⟩,⟨⟨Z907,(R Z4024 u72 72),Z907,Z907⟩,⟨Z1762,(R (R Z5536 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R Z6725 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3046,(R Z7691 u92 92),Z3046,Z3046⟩⟩,⟨⟨Z1065,(R (R Z4542 u32 32) u96 96),Z1065,Z1065⟩,⟨Z1963,(R (R Z5716 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2679,(R Z6903 u74 74),Z2679,Z2679⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),(R Z4900 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u44 44),(R Z6100 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2839 u103 103),(R Z7329 u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1492 93),Z5412,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6504 u92 92),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z2979,(R Z7582 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z941,(R Z4296 u112 112),Z941,Z941⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6798 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3079,(R (R Z7732 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z1122,Z4620,Z1122,Z1122⟩,⟨(R u39 Z1993 39),(R (R Z5740 u32 32) u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2743,(R Z6977 u24 24),Z2743,Z2743⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,Z5342,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6216 u74 74),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2873,(R Z7366 u75 75),Z2873,Z2873⟩⟩,⟨⟨(R u14 Z466 14),Z3857,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z2997,(R Z7629 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z983,(R (R Z4425 u32 32) u96 96),Z983,Z983⟩,⟨Z1850,(R Z5633 u112 112),Z1850,Z1850⟩,⟨Z2640,(R (R Z6826 u24 24) u68 68),Z2640,Z2640⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7772,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1143,(R Z4796 u72 72),Z1143,Z1143⟩,⟨(R u39 Z2037 39),Z5785,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2769,Z7029,Z2769,Z2769⟩,Z3397⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3715,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1382,(R (R Z5363 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R (R Z6292 u64 64) u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2889,(R Z7500 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3881,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6668,Z2522,Z2522⟩,⟨Z3025,(R (R Z7659 u24 24) u64 64),Z3025,Z3025⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4520 u32 32) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1934,Z5669,Z1934,Z1934⟩,⟨Z2662,(R Z6850 u68 68),Z2662,Z2662⟩,⟨Z3209,(R Z7817 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1177,(R Z4837 u72 72),Z1177,Z1177⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5867 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2785,(R Z7120 u92 92),Z2785,Z2785⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4867 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u108 Z2164 108),(R Z6040 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2815,(R Z7285 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨(R u29 Z1470 29),Z5387,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R Z6456 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2958,Z7559,Z2958,Z2958⟩⟩,⟨⟨Z922,(R Z4040 u72 72),Z922,Z922⟩,⟨(R u39 Z1772 39),(R (R Z5540 u32 32) u96 96),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2558 113),(R Z6742 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3050,(R (R Z7704 u64 64) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4550 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R (R Z5721 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R (R Z6920 u24 24) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,(R (R Z5316 u32 32) u96 96),Z1309,Z1309⟩,⟨(R u108 Z2217 108),Z6132,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2846,(R (R Z7334 u24 24) u75 75),Z2846,Z2846⟩⟩,⟨⟨Z360,Z3827,Z360,Z360⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5417,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6524 u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z2985,(R (R Z7587 u64 64) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z958,Z4311,Z958,Z958⟩,⟨Z1830,(R (R Z5599 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u108 Z3084 108),(R Z7740 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z1128,(R Z4676 u112 112),Z1128,Z1128⟩,⟨(R u39 Z1999 39),(R (R (R Z5744 u32 32) u96 96) u112 112),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2749,(R Z6984 u92 92),Z2749,Z2749⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5350,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2297 45),(R (R Z6232 u64 64) u74 74),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2877,(R Z7373 u75 75),Z2877,Z2877⟩⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,⟨(R u93 Z1590 93),(R (R Z5455 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6596,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3002,(R (R Z7637 u24 24) u92 92),Z3002,Z3002⟩⟩,⟨⟨Z988,(R Z4450 u112 112),Z988,Z988⟩,⟨(R u108 Z1858 108),Z5648,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,(R (R Z6831 u68 68) u92 92),Z2646,Z2646⟩,⟨(R Z3179 u64 64),Z7785,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1147,(R (R (R Z4802 u32 32) u72 72) u96 96),Z1147,Z1147⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨Z2773,(R Z7059 u75 75),Z2773,Z2773⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R (R Z5368 u32 32) u96 96) u112 112),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2893,(R (R Z7511 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5507,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6683,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3031,(R Z7664 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z1028,(R (R Z4529 u32 32) u96 96),Z1028,Z1028⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨Z2666,(R Z6858 u68 68),Z2666,Z2666⟩,⟨(R Z3234 u64 64),(R Z7842 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1181,(R Z4842 u72 72),Z1181,Z1181⟩,⟨(R u45 Z2095 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2790 39),(R Z7136 u64 64),(R u39 Z2790 39),(R u39 Z2790 39)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1195,(R (R (R Z4850 u32 32) u72 72) u96 96),Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R Z5992 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2795 39),Z7165,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u14 Z249 14),Z3741,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1412 u75 75),Z5373,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R u113 Z2928 113),(R Z7520 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3996 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z6700 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3037,(R Z7680 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R (R Z4534 u32 32) u96 96) u112 112),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1953,Z5702,Z1953,Z1953⟩,⟨Z2672,(R Z6869 u68 68),Z2672,Z2672⟩,⟨Z3258,(R Z7852 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1266 29),(R Z4874 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2187 u74 74),Z6064,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2828,(R (R Z7321 u75 75) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3795,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5401,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2383 45),(R Z6480 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2964,(R Z7572 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z929,(R (R Z4270 u32 32) u96 96),Z929,Z929⟩,⟨(R Z1813 u103 103),Z5555,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6766 u68 68) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3061,(R Z7710 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z1102,Z4596,Z1102,Z1102⟩,⟨Z1975,(R (R (R Z5733 u32 32) u96 96) u112 112),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6956,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3632,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1323,Z5323,Z1323,Z1323⟩,⟨(R u108 Z2270 108),(R Z6184 u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7345 u75 75) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3840,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5439,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2491 49),Z6548,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z2990,Z7607,Z2990,Z2990⟩⟩,⟨⟨Z968,Z4336,Z968,Z968⟩,⟨(R Z1840 u44 44),(R (R Z5605 u32 32) u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u108 Z3095 108),Z7746,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z1135,Z4716,Z1135,Z1135⟩,⟨Z2030,(R (R Z5749 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2758,(R Z7000 u64 64),Z2758,Z2758⟩,Z3357⟩⟩,⟨⟨⟨Z148,Z3682,Z148,Z148⟩,⟨Z1368,Z5356,Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R Z6260 u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2882,(R Z7390 u75 75),Z2882,Z2882⟩⟩,⟨⟨(R Z536 u12 12),Z3874,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5461 u32 32) u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2515 113),Z6616,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3011,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z997,Z4492,Z997,Z997⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z5658 u32 32) u96 96) u112 112),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2651,(R Z6839 u68 68),Z2651,Z2651⟩,⟨Z3196,(R Z7807 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z1167,(R (R (R Z4815 u32 32) u72 72) u96 96),Z1167,Z1167⟩,⟨Z2048,(R Z5845 u112 112),Z2048,Z2048⟩,⟨Z2778,Z7089,Z2778,Z2778⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,(R (R (R Z4855 u32 32) u72 72) u96 96),Z1199,Z1199⟩,⟨Z2136,(R Z6012 u68 68),Z2136,Z2136⟩,⟨Z2802,(R (R Z7235 u24 24) u74 74),Z2802,Z2802⟩⟩,⟨⟨(R u14 Z261 14),Z3760,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1428,Z5378,Z1428,Z1428⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6432,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2942,Z7540,Z2942,Z2942⟩⟩,⟨⟨Z904,(R (R (R Z4007 u32 32) u72 72) u96 96),Z904,Z904⟩,⟨Z1759,(R (R Z5532 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R (R Z6714 u68 68) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3043,(R (R Z7687 u24 24) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4538 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1960,Z1960⟩,⟨Z2676,(R (R Z6882 u64 64) u68 68),Z2676,Z2676⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),(R Z4888 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2208,Z6084,Z2208,Z2208⟩,⟨(R Z2836 u103 103),(R Z7326 u75 75),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u39 Z310 39),Z3810,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1488 93),(R Z5409 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2975,(R (R Z7577 u24 24) u64 64),Z2975,Z2975⟩⟩,⟨⟨Z933,Z4277,Z933,Z933⟩,⟨Z1818,(R Z5577 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R (R Z6794 u24 24) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7725 u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4608,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z5737 u32 32) u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2736,(R Z6973 u24 24),Z2736,Z2736⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,Z5330,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6200 u74 74),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2870,(R Z7362 u75 75),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z452 65),Z3850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1533 93),Z5444,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2500 49),Z6564,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z2994,(R Z7611 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z972,(R (R Z4377 u32 32) u96 96),Z972,Z972⟩,⟨(R u108 Z1846 108),(R Z5612 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2634,(R (R Z6821 u24 24) u68 68),Z2634,Z2634⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7765 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1140,(R Z4790 u72 72),Z1140,Z1140⟩,⟨(R u39 Z2034 39),Z5757,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2763,Z7013,Z2763,Z2763⟩,Z3393⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3697,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1377,Z5360,Z1377,Z1377⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6280 u75 75),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2886,(R Z7490 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3878,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5472,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6656,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3018,(R (R Z7651 u24 24) u64 64),Z3018,Z3018⟩⟩,⟨⟨Z1004,(R (R Z4514 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z1920 u103 103),(R (R Z5662 u32 32) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2659,(R Z6845 u68 68),Z2659,Z2659⟩,⟨Z3206,Z7813,Z3206,Z3206⟩⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z4827 u32 32) u72 72) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5856 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2782,(R Z7110 u24 24),Z2782,Z2782⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1234,(R Z4864 u72 72),Z1234,Z1234⟩,⟨(R Z2157 u44 44),(R (R Z6028 u64 64) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u39 Z2806 39),(R Z7257 u74 74),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u14 Z267 14),Z3764,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1438 u12 12) u32 32),Z5383,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2952,Z7544,Z2952,Z2952⟩⟩,⟨⟨Z908,(R (R Z4030 u72 72) u112 112),Z908,Z908⟩,⟨Z1763,(R (R (R Z5537 u32 32) u96 96) u112 112),Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z6734 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3047,(R (R Z7696 u64 64) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4546 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1965,(R (R Z5718 u32 32) u96 96),Z1965,Z1965⟩,⟨Z2680,(R (R Z6906 u74 74) u92 92),Z2680,Z2680⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3587,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1299 93),(R Z4901 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u44 44),(R Z6108 u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2840,(R Z7330 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3818,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),Z5413,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6512 u92 92),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z2982,(R Z7583 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z953,Z4297,Z953,Z953⟩,⟨Z1824,(R Z5593 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6800 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3080,Z7733,Z3080,Z3080⟩⟩,⟨⟨Z1124,(R Z4654 u112 112),Z1124,Z1124⟩,⟨(R u39 Z1994 39),(R (R Z5741 u32 32) u96 96),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2745,(R Z6978 u24 24),Z2745,Z2745⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1351,Z5343,Z1351,Z1351⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6220 u74 74),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2874,(R Z7367 u75 75),Z2874,Z2874⟩⟩,⟨⟨(R u14 Z476 14),Z3858,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1564 29),Z5452,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z2998,(R (R Z7633 u24 24) u92 92),Z2998,Z2998⟩⟩,⟨⟨Z984,(R (R Z4426 u32 32) u96 96),Z984,Z984⟩,⟨(R u108 Z1852 108),(R Z5638 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2642,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2642,Z2642⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7773,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1144,(R Z4797 u72 72),Z1144,Z1144⟩,⟨(R u39 Z2038 39),Z5786,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2770,(R Z7055 u75 75),Z2770,Z2770⟩,Z3399⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3716,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1383,(R (R Z5364 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2890,(R (R Z7501 u24 24) u92 92),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3882,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6672 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3026,(R Z7661 u24 24),Z3026,Z3026⟩⟩,⟨⟨Z1016,(R (R Z4525 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1936,(R Z5688 u112 112),Z1936,Z1936⟩,⟨Z2663,(R Z6853 u68 68),Z2663,Z2663⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩,⟨⟨Z1178,(R (R (R Z4838 u32 32) u72 72) u96 96),Z1178,Z1178⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5956 u68 68),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2786,(R Z7122 u92 92),Z2786,Z2786⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4869 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u108 Z2165 108),Z6052,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2817,(R (R Z7291 u64 64) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3773,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1472 29),Z5388,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R Z6460 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2959,(R Z7565 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z923,(R Z4044 u72 72),Z923,Z923⟩,⟨(R u39 Z1782 39),(R (R Z5541 u32 32) u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2575,(R (R Z6747 u64 64) u68 68),Z2575,Z2575⟩,⟨Z3051,(R Z7706 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4551 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,(R (R Z5722 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R Z6947 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,Z5317,Z1310,Z1310⟩,⟨(R u108 Z2218 108),Z6148,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2852,(R (R Z7335 u24 24) u75 75),Z2852,Z2852⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1500,(R (R Z5420 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6528 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z2986,Z7589,Z2986,Z2986⟩⟩,⟨⟨Z959,Z4316,Z959,Z959⟩,⟨Z1831,(R (R Z5601 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u108 Z3086 108),Z7742,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z1131,(R Z4700 u112 112),Z1131,Z1131⟩,⟨(R u39 Z2000 39),(R (R (R Z5745 u32 32) u96 96) u112 112),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2750,(R Z6989 u92 92),Z2750,Z2750⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5351,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2298 45),(R Z6244 u75 75),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2878,(R Z7374 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z532,Z3862,Z532,Z532⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5457 u32 32) u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2511 113),(R Z6600 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3005,(R (R Z7638 u24 24) u92 92),Z3005,Z3005⟩⟩,⟨⟨Z989,(R Z4452 u112 112),Z989,Z989⟩,⟨(R u108 Z1861 108),(R (R Z5653 u32 32) u96 96),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2647,(R (R Z6833 u68 68) u92 92),Z2647,Z2647⟩,⟨(R Z3181 u64 64),(R Z7786 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1148,(R Z4804 u72 72),Z1148,Z1148⟩,⟨Z2043,(R Z5807 u112 112),Z2043,Z2043⟩,⟨Z2774,(R Z7060 u75 75),Z2774,Z2774⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),(R (R Z5369 u32 32) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u49 Z2895 49),(R Z7514 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3886,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5508,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6684,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3032,(R Z7665 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4530 u32 32) u96 96),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1945,Z5697,Z1945,Z1945⟩,⟨Z2667,(R Z6859 u68 68),Z2667,Z2667⟩,⟨(R Z3235 u64 64),Z7844,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1184,(R Z4846 u72 72),Z1184,Z1184⟩,⟨Z2107,(R Z5976 u68 68),Z2107,Z2107⟩,⟨Z2791,Z7147,Z2791,Z2791⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1196,(R (R (R Z4852 u32 32) u72 72) u96 96),Z1196,Z1196⟩,⟨(R u109 Z2122 109),(R Z5996 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,(R Z7207 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u14 Z255 14),Z3756,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1415,Z5375,Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u113 Z2933 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4000 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R Z5527 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6704,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3038,(R (R Z7681 u24 24) u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R (R Z4535 u32 32) u96 96) u112 112),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1954,(R (R Z5708 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2673,(R (R Z6873 u64 64) u68 68),Z2673,Z2673⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1267 29),(R Z4875 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨Z2831,(R Z7322 u75 75),Z2831,Z2831⟩⟩,⟨⟨Z300,Z3797,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5402,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6484 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z2965,(R Z7574 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z930,(R (R Z4272 u32 32) u96 96),Z930,Z930⟩,⟨(R Z1814 u103 103),(R Z5567 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6770 u68 68) u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3067,(R (R Z7711 u64 64) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z1112,Z4600,Z1112,Z1112⟩,⟨Z1976,(R (R Z5734 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6957,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1327,Z5324,Z1327,Z1327⟩,⟨(R u108 Z2271 108),(R (R Z6188 u24 24) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2867,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z406,Z3842,Z406,Z406⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6552,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z2991,Z7608,Z2991,Z2991⟩⟩,⟨⟨Z969,Z4356,Z969,Z969⟩,⟨(R Z1843 u44 44),(R (R Z5606 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2626,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2626,Z2626⟩,⟨(R Z3100 u92 92),(R Z7747 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1136,(R Z4787 u72 72),Z1136,Z1136⟩,⟨(R u39 Z2031 39),(R (R Z5750 u32 32) u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2759,Z7001,Z2759,Z2759⟩,Z3359⟩⟩,⟨⟨⟨Z154,Z3684,Z154,Z154⟩,⟨Z1369,Z5357,Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R Z6264 u75 75),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2883,(R (R Z7394 u64 64) u75 75),Z2883,Z2883⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3875,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1659,(R (R Z5462 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3012,(R Z7643 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z998,(R Z4496 u112 112),Z998,Z998⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5659 u32 32) u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2652,(R Z6840 u68 68),Z2652,Z2652⟩,⟨Z3198,Z7809,Z3198,Z3198⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4817 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2049,(R Z5846 u112 112),Z2049,Z2049⟩,⟨Z2779,(R Z7096 u92 92),Z2779,Z2779⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1200,(R (R (R Z4856 u32 32) u72 72) u96 96),Z1200,Z1200⟩,⟨Z2145,(R Z6016 u68 68),Z2145,Z2145⟩,⟨(R u39 Z2803 39),(R (R Z7240 u74 74) u92 92),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u14 Z262 14),Z3761,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1434 u12 12) u32 32),Z5379,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨Z905,(R (R (R Z4008 u32 32) u72 72) u96 96),Z905,Z905⟩,⟨Z1760,(R (R Z5533 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u113 Z2552 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3044,(R Z7688 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4540 u32 32) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1961,(R (R Z5714 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2677,(R (R Z6883 u64 64) u68 68),Z2677,Z2677⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),(R Z4898 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨(R Z2837 u103 103),(R Z7327 u75 75),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u39 Z319 39),Z3811,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1489 93),(R Z5410 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6496 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2976,(R Z7579 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z934,Z4280,Z934,Z934⟩,⟨Z1819,(R Z5580 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R (R Z6795 u68 68) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7729 u64 64) u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),Z4612,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1987 39),(R (R (R Z5738 u32 32) u96 96) u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2737,(R Z6974 u24 24),Z2737,Z2737⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1332,Z5340,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6204 u74 74),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2871,(R Z7364 u75 75),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),Z3854,(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R u93 Z1535 93),Z5448,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),(R Z6568 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z2995,(R Z7622 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z979,(R (R Z4378 u32 32) u96 96),Z979,Z979⟩,⟨Z1847,Z5621,Z1847,Z1847⟩,⟨Z2638,(R (R Z6823 u24 24) u68 68),Z2638,Z2638⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7770,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1141,(R (R Z4794 u72 72) u112 112),Z1141,Z1141⟩,⟨(R u39 Z2035 39),(R Z5769 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2764,Z7014,Z2764,Z2764⟩,Z3394⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1378,Z5361,Z1378,Z1378⟩,⟨(R u109 Z2313 109),(R Z6284 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2887,Z7493,Z2887,Z2887⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3879,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5476 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),Z6660,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3019,(R Z7652 u24 24),Z3019,Z3019⟩⟩,⟨⟨Z1005,(R (R Z4516 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2660,(R (R Z6847 u64 64) u68 68),Z2660,Z2660⟩,⟨Z3207,(R Z7814 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4834 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5865 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,(R Z7112 u24 24),Z2783,Z2783⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1240,(R Z4865 u72 72),Z1240,Z1240⟩,⟨(R Z2158 u44 44),Z6032,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u39 Z2807 39),(R Z7269 u74 74),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨(R u29 Z1468 29),Z5384,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6451 u24 24) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2953,(R Z7545 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z920,(R (R Z4032 u72 72) u112 112),Z920,Z920⟩,⟨Z1765,(R (R Z5538 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3048,(R Z7697 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4548 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,(R (R Z5719 u32 32) u96 96),Z1967,Z1967⟩,⟨Z2681,(R Z6909 u74 74),Z2681,Z2681⟩,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1304,(R Z4902 u72 72),Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z6120,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2841,(R (R (R Z7332 u24 24) u75 75) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨(R u93 Z1495 93),Z5414,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6516 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z2983,(R Z7584 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z954,Z4300,Z954,Z954⟩,⟨Z1825,Z5595,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6801 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u108 Z3081 108),Z7735,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z1125,(R Z4656 u112 112),Z1125,Z1125⟩,⟨(R u39 Z1996 39),(R (R Z5742 u32 32) u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2747,(R Z6980 u24 24),Z2747,Z2747⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5345,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6224 u74 74),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2875,(R Z7368 u75 75),Z2875,Z2875⟩⟩,⟨⟨(R u14 Z478 14),Z3859,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1566 29),Z5453,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z2999,(R (R Z7634 u24 24) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z985,(R (R Z4428 u32 32) u96 96),Z985,Z985⟩,⟨(R u108 Z1855 108),(R Z5644 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2644,(R (R Z6829 u68 68) u92 92),Z2644,Z2644⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7774,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1145,(R Z4798 u72 72),Z1145,Z1145⟩,⟨(R u39 Z2039 39),(R Z5797 u112 112),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2771,(R (R Z7057 u75 75) u92 92),Z2771,Z2771⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,(R (R Z5366 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z6356 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2891,(R Z7504 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R (R Z776 u75 75) u77 77) 79),Z3883,(R u79 (R (R Z776 u75 75) u77 77) 79),(R u79 (R (R Z776 u75 75) u77 77) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5498,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6676,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3029,(R Z7662 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z1019,(R (R Z4526 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1937,(R Z5693 u112 112),Z1937,Z1937⟩,⟨Z2664,(R (R Z6855 u64 64) u68 68),Z2664,Z2664⟩,⟨(R Z3232 u64 64),(R Z7839 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1179,(R Z4839 u72 72),Z1179,Z1179⟩,⟨Z2083,(R Z5960 u68 68),Z2083,Z2083⟩,⟨Z2787,(R Z7126 u92 92),Z2787,Z2787⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z4871 u72 72) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u108 Z2173 108),(R Z6055 u24 24),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2818,(R Z7311 u75 75),Z2818,Z2818⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3774,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1473 29),Z5389,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R Z6464 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2961,(R Z7566 u64 64),Z2961,Z2961⟩⟩,⟨⟨Z924,Z4253,Z924,Z924⟩,⟨(R u39 Z1783 39),Z5547,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2576 49),(R (R Z6754 u68 68) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3052,(R Z7707 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z1091,(R (R Z4552 u32 32) u96 96),Z1091,Z1091⟩,⟨Z1972,(R (R Z5723 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6950,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,Z5318,Z1315,Z1315⟩,⟨(R u108 Z2220 108),Z6152,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2861 u64 64),(R (R Z7341 u24 24) u75 75),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3830,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),(R Z5426 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6532 u64 64) u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z2987,Z7597,Z2987,Z2987⟩⟩,⟨⟨Z960,(R (R Z4325 u32 32) u96 96),Z960,Z960⟩,⟨Z1834,(R (R Z5602 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6809 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3089,Z7743,Z3089,Z3089⟩⟩,⟨⟨Z1132,(R Z4702 u112 112),Z1132,Z1132⟩,⟨(R u39 Z2001 39),(R (R (R Z5746 u32 32) u96 96) u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2754,(R Z6990 u92 92),Z2754,Z2754⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1358 u74 74),(R (R Z5352 u32 32) u96 96),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2299 45),(R (R Z6248 u24 24) u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2879,(R Z7375 u75 75),Z2879,Z2879⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3866,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1592 93),(R (R Z5458 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6608,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3006,(R (R Z7639 u24 24) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z991,(R (R Z4470 u32 32) u96 96),Z991,Z991⟩,⟨(R Z1867 u68 68),(R (R Z5654 u32 32) u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,(R (R Z6834 u68 68) u92 92),Z2648,Z2648⟩,⟨(R Z3182 u64 64),Z7789,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1160,(R Z4809 u72 72),Z1160,Z1160⟩,⟨Z2044,Z5815,Z2044,Z2044⟩,⟨Z2775,(R Z7066 u75 75),Z2775,Z2775⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5370 u32 32) u96 96),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2916,(R Z7516 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3918,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5510 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z6688 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3033,(R (R Z7666 u24 24) u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4531 u32 32) u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1946,(R Z5699 u112 112),Z1946,Z1946⟩,⟨Z2669,(R Z6860 u68 68),Z2669,Z2669⟩,⟨Z3237,Z7846,Z3237,Z3237⟩⟩,⟨⟨Z1186,(R Z4847 u72 72),Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R Z5980 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2792,Z7148,Z2792,Z2792⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35960 ok35960)
