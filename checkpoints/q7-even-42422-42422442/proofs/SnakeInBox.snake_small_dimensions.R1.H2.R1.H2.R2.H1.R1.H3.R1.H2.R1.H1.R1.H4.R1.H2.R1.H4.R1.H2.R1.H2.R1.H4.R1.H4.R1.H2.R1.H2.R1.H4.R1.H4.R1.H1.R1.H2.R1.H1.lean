import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s37422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523620417) (lf 8560226090190170095654) (lf 155653)) (node (lf 15100780689) (lf 1116988376039227438) (lf 15100780689) (lf 15100780689)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 1130531061630828592) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731907719) (lf 3408175) (lf 134155988795496) (lf 9731907719)) (node (lf 7181017131) (lf 14227767363) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 112162400469046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 5239505895649074839560) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745353871) (lf 3309929) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 8265042144118633463824) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9150593984532266614870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 82472767504396) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 864780749122306076) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508519) (lf 7084333437505344225310) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 1130538755796418572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672183) (lf 130851816718356) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1597579) (lf 3482023) (lf 114361021104176) (lf 1597579)) (node (lf 55528894341157) (lf 1135006070465912884) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 138004279394360) (lf 8523604055) (lf 8523604055))) (node (node (lf 15944059559947) (lf 3408193) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 1135030259721961507) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503909063) (lf 7896161332227578953792) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750792) (lf 3506557) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 86871887822876) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 1130480481410842632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1062926485121597452) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 774708756708950046) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220062870) (lf 109961766567966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12618104422856248672278) (lf 85222083723284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 127553416003606) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 15838576696) (lf 10000375941)) (node (lf 127005875364007) (lf 1144014371850010678) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 136351119769646) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958095056) (lf 1130534361507938372) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293049477) (lf 3162443) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 1135043453861691459) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 112163608428616) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 8560081958509419560968) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114910844559501) (lf 878297594512916496) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 10402988040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329169461) (lf 6494001589552452780046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 1144003926154002462) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 7527055302971760164908) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 792724804284579878) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 9076590807967389319204) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 114362497499206) (lf 9597689991)) (node (lf 7046897703) (lf 918844280247222307) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130534362313244752) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3539287) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 6715398548333900709904) (lf 61026049777679) (lf 61026049777679)) (node (lf 12175328511995280900106) (lf 117661435084876) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429788191944845590604) (lf 8707800026287440527368) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 9298077833243826683932) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1008921229187940496) (lf 1130500272888872972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298276040563618513076) (lf 135249460641806) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399830) (lf 1116987276527599660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056371) (lf 7822338316140471222316) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 9003074047650059616292) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8120967233) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 15101075601) (lf 1144009973803499566) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1130534360165761072) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490069641) (lf 3424565) (lf 135255903092846) (lf 13490069641)) (node (lf 15772000427) (lf 1144030864524427348) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7674476113383164837896) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3309933) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 116557896908816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 138552827412566) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291503) (lf 90169349013516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 954852741669879836) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 9371729702649489375262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 792718756098211854) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 7305649325995941199894) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 3326217) (lf 134152230699056) (lf 1089541)) (node (lf 125905692565637) (lf 918834390481076278) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 9150503890549486485550) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 138005219033144) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 3547567) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 1144037461594194016) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 3408255) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 7895981168451274506268) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966988999) (lf 747682759421771784) (lf 14966988999) (lf 14966988999)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 864780749256523806) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 116558836432926) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 10403102742) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 6494001601647080685604) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221666949) (lf 3211543) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 1035927981531652258) (lf 954868685058244672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575601) (lf 7822239241346715402292) (lf 12953575601) (lf 12953575601)) (node (lf 876579) (lf 16845946950) (lf 876579) (lf 876579))) (node (node (lf 6346382602072256233604) (lf 3440973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 85771570872336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 9150593976835685220424) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 936823494652919816) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202705) (lf 819734301515366416) (lf 14027202705) (lf 14027202705)) (node (lf 16308953267) (lf 8265006121918684200988) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1130531058946473992) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 792711603501269006) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 878297596391964716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 137999849816102) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 1098968476816965668) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 129755660517446) (lf 10134610055)) (node (lf 7046832165) (lf 954875276826345507) (lf 7046832165) (lf 7046832165)) (node (lf 97926090784102505085681668) (lf 9150593965840568942644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 15838961772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 136353133035596) (lf 1925323) (lf 1925323)) (node (lf 13429788191944442740780) (lf 134149546344456) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 29139004465157) (lf 1116982327450206224) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573477) (lf 8265105201110486532124) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1130511268005314572) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040562678857908) (lf 747678905762365460) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095695) (lf 1144008874291871788) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150015983770) (lf 9150503889449974857772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 96767425577008) (lf 1663131) (lf 1663131)) (node (lf 140204310388959) (lf 8560081975002093977638) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 11811618864) (lf 1335429)) (node (lf 352291) (lf 918833290969448500) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 108862053597240) (lf 16980353229) (lf 16980353229))) (node (node (lf 5033271307) (lf 3506487) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 14362001475) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 9298167919530025418806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 123154966773776) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 139653010145376) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 747674507715854348) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256632915856606773254) (lf 10469269532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 9150395795362336374814) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 1130512367651176462) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 91269531746326) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 9076897059339120836656) (lf 1409392645)) (node (lf 1026919682161262724) (lf 1008913531129298998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 9150539919346505515054) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 13154607172) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787531) (lf 3260741) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 16643981379) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 747672308692598792) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456911) (lf 3178881) (lf 11879456911) (lf 11879456911)) (node (lf 97318457409680) (lf 9371720694350722990108) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730767) (lf 85221278416904) (lf 16040730767) (lf 16040730767)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237129) (lf 963877533244899358) (lf 1237129) (lf 1237129)) (node (lf 4362543157) (lf 123155906297886) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 90170355810340) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 91270471270436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 114362363281476) (lf 1006706695)) (node (lf 3288653861) (lf 1008913531800387648) (lf 3288653861) (lf 3288653861)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 9371657637358869921808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 138551887888456) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 918823943845543952) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579237) (lf 7527172387765978988572) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 1130534357481406472) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028021) (lf 936826793187803150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312397) (lf 918828887084204067) (lf 10537312397) (lf 10537312397)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 9002893903664964468772) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 127557308317776) (lf 13355901063)) (node (lf 3825606665) (lf 13690830915) (lf 3825606665) (lf 3825606665)) (node (lf 117111747322053) (lf 138550545711156) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 16846323828) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671497359) (lf 3490145) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510351) (lf 7822230214356251344912) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710789) (lf 123159530176596) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 7674485122781442850828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645083369476) (lf 1134986279256612880) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098981675319574692) (lf 9298167905236374257692) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929188018558074372242) (lf 1130517865075179532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 882786895388934164) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10671595665) (lf 819750794189783086) (lf 10671595665) (lf 10671595665)) (node (lf 4362575901) (lf 9371900847131911159852) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1130511270421233712) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443547838) (lf 11140530214) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1098975073886732336) (lf 1335431)) (node (lf 1466531) (lf 12080144436) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9298023799943902789678) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1269816) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3473723) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 15033172035) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 139650191573046) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 7674485120582419595272) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477615) (lf 9298275985030361579536) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 138555109113976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 96766418878476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 1116978477548462108) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 8265006123018195828766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 10066788374) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 13959299128) (lf 9463472261)) (node (lf 3154436103) (lf 1116992774085738550) (lf 3154436103) (lf 3154436103)) (node (lf 17114325175) (lf 123156980039726) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3227975) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 16913031292) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 8707610875103090622472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97316510998665) (lf 878288798419763216) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 999913480043151502) (lf 891797947497889800) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727329415253) (lf 6493992582353198022670) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 10603749406) (lf 253979) (lf 253979)) (node (lf 516157) (lf 136350046027806) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 11007123492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437736) (lf 96768029491236) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 129755526299716) (lf 4764852231)) (node (lf 3825606695) (lf 13087801408) (lf 3825606695) (lf 3825606695)) (node (lf 1614019) (lf 7527172400960118521908) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1044949473161969744) (lf 1990887) (lf 1990887))) (node (node (lf 25839664226315) (lf 3539285) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060967) (lf 7527046280379342618640) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 8265096220299510841420) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 7674737322161552801800) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 738675560435449868) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 108861181181966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 1008900885470511148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 9298023798844391161900) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 16845684774) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703836) (lf 129753378816036) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1140924423) (lf 3440941) (lf 135253889826896) (lf 1140924423)) (node (lf 10920940892388130586632) (lf 1144026466477916236) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071984265065775208) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 100065222246416) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 136353669906516) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 666609714423037964) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136283283) (lf 774708756574732316) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 139648446742556) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 108861583835156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12953313425) (lf 1008901984982138926) (lf 12953313425) (lf 12953313425)) (node (lf 8389107765) (lf 9371954890327439704108) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1130517867491098672) (lf 8389369941) (lf 8389369941)) (node (lf 8523849825) (lf 1107976775717552166) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 286725) (lf 8389599329) (lf 127554489745446) (lf 286725)) (node (lf 1581201) (lf 1116988373153112110) (lf 1581201) (lf 1581201)) (node (lf 12953559213) (lf 98967723868206) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1062946279485440048) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004103) (lf 3457327) (lf 135255500439656) (lf 13490004103)) (node (lf 7181033515) (lf 14228676692) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 116560447045686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 109960827043856) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 9298167937122211463254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 6125057699778824273932) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408773) (lf 864776894858919964) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508503) (lf 8264925058224903012382) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 738675560569667598) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440087) (lf 134150351650836) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1335443) (lf 3514795) (lf 8560226095687728234544) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1144013272338382900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 7822338317239982850094) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 129752774836280) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957888523) (lf 3440961) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 8265096213702441074752) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605734408) (lf 3539325) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 9297870667660967264284) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 698136016694919176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 1071933684510556172) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 783715955963707422) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 112160789856286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 10403086356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147497) (lf 130851950936086) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 15972810808) (lf 11074117765)) (node (lf 127005338427527) (lf 1144014369366499382) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 138550143057966) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130538759554515012) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3244363) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 1144052854756982908) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 116561655005256) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 8707655911099364409352) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456905) (lf 810737552788455440) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 9127813128) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 747675607227482126) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 1144001175226966046) (lf 1269899) (lf 1269899)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1130500274633703462) (lf 778323) (lf 778323)) (node (lf 1007731) (lf 11006312484) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 8560226107782356140102) (lf 10134560903)) (node (lf 7046750217) (lf 918844288233209928) (lf 7046750217) (lf 7046750217)) (node (lf 46734412161093) (lf 8265105214304626065460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1130537660848177232) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 7084333429808762830864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 123158993305676) (lf 1679563) (lf 1679563)) (node (lf 13429720636300764741676) (lf 127552476479496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465171) (lf 10939924496) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 76969572261900) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 738671706507608084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777399822) (lf 1116987273641484332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1071947981182058534) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 792724797640802342) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 1729451534465302592) (lf 9076897053841562697766) (lf 1106053)) (node (lf 1008911880251736208) (lf 1144009971319988270) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12685058205) (lf 9150404811357684154414) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130538758212337712) (lf 14832804045) (lf 14832804045))) (node (node (lf 900799099506311300) (lf 3359031) (lf 135256305746036) (lf 900799099506311300)) (node (lf 11745452171) (lf 1008923975214694486) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 117659958689846) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3342701) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 9150539902853831098384) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 139652339056726) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740300103782) (lf 8560027917512914272268) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 30238650327059) (lf 1008895937198424092) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 6715425577628246376478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1130500273023090702) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 90170020102166) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 3178765) (lf 135251742343216) (lf 872488965)) (node (lf 810742502000967812) (lf 954863187500105782) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 9371864819434403758126) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3178821) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 1144037463741677664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956873) (lf 3473791) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783057) (lf 8264916049926136627228) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730823) (lf 1130494775062216712) (lf 16040730823) (lf 16040730823)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 918823944785068062) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 9371900839435329765406) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 16845553686) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131065) (lf 747687701855387684) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 108864805060676) (lf 13221798021)) (node (lf 1035923583015338118) (lf 963875884313002048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953559217) (lf 8264961099116549947444) (lf 12953559217) (lf 12953559217)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3457357) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 9150287701274697891856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 9298167929425630068808) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 9127264264) (lf 7449960523) (lf 7449960523))) (node (node (lf 7674638247921714299016) (lf 878301992559493136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 105563585773596) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 1062934733338279944) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 7674638246268285353998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 810742501865848876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 1007699) (lf 882796796832153638) (lf 1007699) (lf 1007699)) (node (lf 2056435) (lf 1107975676205924388) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 130855172161606) (lf 11208351879)) (node (lf 3825508361) (lf 954875282128011340) (lf 3825508361) (lf 3825508361)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 16846258284) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3375457) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663115) (lf 138552156323916) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 135249057988616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509573) (lf 1116971880478695440) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 891797947766325260) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7231871355800711905300) (lf 2023543) (lf 2023543))) (node (node (lf 14966841503) (lf 1144008871808360492) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 96765278093360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310388927) (lf 8707655927592038826022) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1044931877552980016) (lf 1597573)) (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 8265006131814288850990) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 138001997414456) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3359035) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 14362894422) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 9371954895824997842998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 6124958618387998687240) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175837705) (lf 3359091) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719405) (lf 136349106503696) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 9298276029010826690656) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 91268860657676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777044238822162438) (lf 10940022812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418967) (lf 8264961087021922041886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 16845488142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 792716001547780118) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 13153894456) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 12215148598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 8265105211006091182126) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 13154345028) (lf 2089183) (lf 2089183))) (node (node (lf 95118293049483) (lf 3293509) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577771) (lf 16644595832) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 116561319460899) (lf 14026940559) (lf 14026940559)) (node (lf 864788446912544912) (lf 7084333436405832597532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040681671) (lf 137997836550152) (lf 16040681671) (lf 16040681671)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220745) (lf 1008895937332641822) (lf 1220745) (lf 1220745)) (node (lf 66524816023605) (lf 9150593953745941037086) (lf 66524816023605) (lf 66524816023605)) (node (lf 999917328870719638) (lf 882795697320525860) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437736) (lf 8560036937906308562980) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 3825524773) (lf 12885426211) (lf 3825524773) (lf 3825524773)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 13959913552) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582788) (lf 3375445) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 6420241635954756255760) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 139651399532616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 918841536031588368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 109961632350236) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 698136016963354636) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205973) (lf 9529917454) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12684861581) (lf 918828892922937388) (lf 12684861581) (lf 12684861581)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 936839992360697894) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 108862657576996) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 129756331606096) (lf 13356032135)) (node (lf 7046897713) (lf 13691805772) (lf 7046897713) (lf 7046897713)) (node (lf 125907840344261) (lf 139650057355316) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 16846340214) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221931) (lf 98965710602256) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551710733) (lf 9150593983432754987092) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 78074720927756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537312403) (lf 1144003925214478352) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574676) (lf 9371954881531346681884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 10403020812) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 9932570644) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302673) (lf 864786796906020910) (lf 1302673) (lf 1302673)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 891809493645049904) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 1044926379994841126) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1107982273275691056) (lf 1597575)) (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9371810776238875213870) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1007672) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3506491) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 109964048269376) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 78074452492296) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244958226898321416) (lf 3219847) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288719377) (lf 6641539521041959993372) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 139654620758136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 936825693676175372) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546503) (lf 1134992876326379548) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161190) (lf 105563719991326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426780905495) (lf 1071941932995690510) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 107762206408726) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 1044949469739221048) (lf 10000343173)) (node (lf 56628540203047) (lf 1116992771199623222) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 9150593962542034059310) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1062957274601717828) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 17046986878) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 138551351017536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 792708304966385672) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 7527082315773431414812) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074081079438) (lf 1130512367248523272) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727597867093) (lf 738668407972724750) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221203) (lf 13087522846) (lf 221203) (lf 221203)) (node (lf 499763) (lf 138549069316126) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1044925283906158628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122600) (lf 8560081973902582349860) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 130855037943876) (lf 2617434119)) (node (lf 3288653833) (lf 1135012667535679552) (lf 3288653833) (lf 3288653833)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1130531063778312272) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204103) (lf 3359063) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026184060943) (lf 94567664025616) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 116561923440716) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 108860778528776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8265060165114212745244) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 747682759690207244) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 114358739402766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 7527172396562072010796) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1044926383417786406) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703804) (lf 130852890460196) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1140924421) (lf 3457325) (lf 8707908152260916215888) (lf 1140924421)) (node (lf 10920940896786848186376) (lf 1008922875703066708) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 117111747289221) (lf 9298023804341949300790) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 9150404794865009737744) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 138552693194836) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 81373255860236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 1130531059214909452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538359) (lf 114359142055956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286289) (lf 1008913530592428078) (lf 1286289) (lf 1286289)) (node (lf 4094009373) (lf 136350985551916) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 11812429872) (lf 6241820701) (lf 6241820701)) (node (lf 8523849793) (lf 107763280150566) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 90119) (lf 8389599297) (lf 129753513033766) (lf 90119)) (node (lf 1843345) (lf 1135002774548742190) (lf 1843345) (lf 1843345)) (node (lf 12953559197) (lf 7896026214343152943150) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1130533260654116912) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731907717) (lf 3506479) (lf 130857722298476) (lf 9731907717)) (node (lf 11745468587) (lf 1117009263874179139) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 6493884492663606050824) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 112159850332176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 9371954913417183887446) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 918823944650850332) (lf 14295670933) (lf 14295670933)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 747682759824424974) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440055) (lf 135249863294996) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1597587) (lf 3178761) (lf 127555160834096) (lf 1597587)) (node (lf 99517413499013) (lf 864791194952532022) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 8265060175009817395246) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 138004547862584) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3473729) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 1135030259721961539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503777927) (lf 116561118134336) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 6493992579054663139336) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477585) (lf 7084324429206577840156) (lf 4362477585) (lf 4362477585)) (node (lf 14027415751) (lf 1130481580922486792) (lf 14027415751) (lf 14027415751)) (node (lf 111830139851395719213236274) (lf 1098955282677432332) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429905047) (lf 810737553727979550) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 9150503881753393463326) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 16845537300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147449) (lf 134150485868566) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 16375513144) (lf 13221601413)) (node (lf 127005875298439) (lf 900825489529700416) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362543153) (lf 139649654702126) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 13288824902) (lf 876645) (lf 876645))) (node (node (lf 112711552835717) (lf 3375437) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 1144052852273938499) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 117661166649416) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080077512) (lf 8781442887394336833544) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14026940553) (lf 878300893047848976) (lf 14026940553) (lf 14026940553)) (node (lf 16308936883) (lf 7527136358968959959068) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 16845438984) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320661) (lf 91268994875406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 95669054717996) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 91263223513115) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 1044925280483213348) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 8707800060372300988486) (lf 11208302727)) (node (lf 3825606693) (lf 13422362691) (lf 3825606693) (lf 3825606693)) (node (lf 46734412128261) (lf 117659824472116) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 15570526312) (lf 1990851) (lf 1990851))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 7527055287578597376016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 9150593979034708475980) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845393964) (lf 129751499767816) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46731190509587) (lf 9664225296) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 85221546852364) (lf 5839167571) (lf 5839167571)) (node (lf 9150688575524852891828) (lf 90169885884436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572064459407374) (lf 1135001675037114412) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 8265060173910305767468) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1130534359494672422) (lf 1728667) (lf 1728667)) (node (lf 8523800687) (lf 7674638259462424887334) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 891809487940681776) (lf 1138821)) (node (lf 303139) (lf 819754099167117364) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 9371765740242601426990) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 107762541953080) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3424567) (lf 9076897093423981297774) (lf 1138699)) (node (lf 15772016811) (lf 1008923977362178134) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 123157516910646) (lf 47833655336967) (lf 47833655336967)) (node (lf 9003074085041038983332) (lf 8707493781512778776584) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854089) (lf 3162479) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 9298113855443775946768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 136354475212896) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648378493627318318) (lf 9002749775282748817420) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 30238650327047) (lf 1008892084880957468) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 85221681070094) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 8560027923010472411158) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8781695110963702595632) (lf 2483101701)) (node (lf 1026919682631049378) (lf 963870386754863158) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 8265096203806836424750) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 16643981347) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 8707601867903835865096) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 3506559) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 94568469331996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027382927) (lf 792718755695558664) (lf 14027382927) (lf 14027382927)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 954852741804097566) (lf 1237141) (lf 1237141)) (node (lf 66524816023607) (lf 117658348077086) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306077753) (lf 7231871364596804927524) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 8560181070686570725444) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 1008911876090232867) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 100067638165556) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 9371648630159615164432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 9371954905720602493000) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1044909887320424456) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 864780748316999696) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 9150449837458353291292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513254010118275088) (lf 1130533257969762312) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104933028069) (lf 96766553096206) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164998020038606860) (lf 819749701120606252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1130511269750145062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 107763145932836) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 134153707094086) (lf 13355835527)) (node (lf 7046897701) (lf 1008918477656555596) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115941660810297348) (lf 9371954894725486215220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 15973179502) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 9371729694952907980816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 8707908112678497615880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 1116999919636250640) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511255) (lf 91269397528596) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140077751713934) (lf 810743601377476654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 8265096202707324796972) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 138000520904752) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 9076590809066900946982) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 1062946276330897456) (lf 1138823)) (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 105564793733166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 114359611818040) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476770955) (lf 3391803) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 15033172003) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736550504384708614) (lf 136351656640566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 6493893499862860808200) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622125) (lf 138548129792016) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 9372063005305799114848) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 792710503989641228) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546515) (lf 10469531676) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 100066161770526) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 1044920335231418382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 96767089967126) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 1098986069003108408) (lf 4630683653)) (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 16845930564) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3162439) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 16912769148) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 9298167925027583557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 91268592222216) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 114910844559503) (lf 1597475) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995960976) (lf 7822203199355556839452) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040648847) (lf 882790748243132424) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 135249326424076) (lf 2007157) (lf 2007157))) (node (node (lf 10067542152) (lf 1008913529518686238) (lf 10067542152) (lf 10067542152)) (node (lf 8120639541) (lf 9298167906335885885470) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951382) (lf 891802896575283236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437736) (lf 8707610890496253411364) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 2617548809) (lf 12886237248) (lf 2617548809) (lf 2617548809)) (node (lf 614467) (lf 9150449850652492824628) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 13959651408) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 6641602564839673528336) (lf 26941189349415) (lf 26941189349415)) (node (lf 936859236700815496) (lf 9298276015816687157320) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 9371846795140289593372) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 698139315498287116) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205941) (lf 1044913185855307790) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14832345229) (lf 918841537910636588) (lf 14832345229) (lf 14832345229)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130517866820010022) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 114360215797796) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 130855843250256) (lf 7305658333200028598407)) (node (lf 7046832137) (lf 1117004865827602499) (lf 7046832137) (lf 7046832137)) (node (lf 112713432342661) (lf 7822284278442500816950) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1062977065811017832) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 9150395787665754980368) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162629) (lf 9298167936022699835476) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 6051198665889813790732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925139) (lf 1143993478645571600) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 136349911810076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135158341) (lf 9396248588) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 1044916484390191124) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581215) (lf 918829992434565166) (lf 1581215) (lf 1581215)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1130512369932877872) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 1062940778772758566) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 107763951239216) (lf 1204363)) (node (lf 3557138469) (lf 1116991671687995444) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 2056248) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 1117015863829921888) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 7822338327135587500096) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 8559928836122088685576) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416622097) (lf 7526983236581629083676) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 139654889193596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 9395699724) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 1144003926019784732) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 9371810767442782191646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104422856248672326) (lf 1130534357884059662) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372058511608756486326) (lf 108861718052886) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 1062963868517138488) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 9298167915131978907694) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 1130533261996294212) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 17046683715) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 7674638242969750470664) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 878296495001272336) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 8264952078723155656732) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159822) (lf 936833943771676680) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867061) (lf 90169483231246) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286299) (lf 1134996726899245086) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 139648580960286) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1062939682415673380) (lf 778333) (lf 778333)) (node (lf 16712106216) (lf 8707655926492527198244) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 134153572876356) (lf 4764917767)) (node (lf 7046832167) (lf 1144019869408149568) (lf 7046832167) (lf 7046832167)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1062963871671484496) (lf 1892515) (lf 1892515))) (node (node (lf 25839664226311) (lf 3408215) (lf 25839664226311) (lf 25839664226311)) (node (lf 25841409253391) (lf 9150359758868735950864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 9150539935839179931724) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 59930162339885) (lf 114358336749576) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161436819) (lf 1008885487811190800) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 1130494775330652172) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664330421) (lf 127552879132686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551816850382935736334) (lf 11543273516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 1139548161054572732) (lf 134151425392676) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899086345) (lf 3506477) (lf 129757942218856) (lf 4899086345)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 9371810780636921724982) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 131404458762415) (lf 9371765723749927010320) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 139652204838996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6051207673089068548108) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147990677) (lf 810737553593761820) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 94568603549726) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 1062934733606715404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204444672231) (lf 127553281785876) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581213) (lf 11678277678) (lf 1581213) (lf 1581213)) (node (lf 8389107757) (lf 138550008840236) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 16845766704) (lf 8389369933) (lf 8389369933)) (node (lf 8523817057) (lf 108862791794726) (lf 8523817057) (lf 8523817057)))))) (node (node (node (node (node (lf 286739) (lf 8389402689) (lf 134151559610406) (lf 286739)) (node (lf 1843393) (lf 1135002771931029550) (lf 1843393) (lf 1843393)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1071953478740197424) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004101) (lf 3391797) (lf 134156257230956) (lf 13490004101)) (node (lf 11611234443) (lf 1135023662652096579) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 630578718380752904) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 9150503874056812068880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 136353804124246) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 738667308461096972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 918820090991370268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 9150368773764572102686) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 1130494775464869902) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775308983) (lf 7231862349700968775702) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 129754184122416) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 864791188510081078) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 130852286480440) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143965709) (lf 3506497) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 1135030264486920288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 9150539929242110165056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 738665109437841416) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783085) (lf 7527046286976412385308) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730827) (lf 738675560167014408) (lf 16040730827) (lf 16040730827)) (node (lf 16577896691) (lf 1107962482066391052) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 819744752982736926) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 8265096195010743402526) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1044920335634071572) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 135249997512726) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 16509747256) (lf 11074183301)) (node (lf 819750800901554310) (lf 918839888039215168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 9372080992216517935150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 13288562758) (lf 843811) (lf 843811))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 6641530507245635469328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 123158724870216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 9002803816279254106120) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559497) (lf 819744752043212816) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 1044920334828765192) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320629) (lf 8560036925811680657422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478020865789331144716) (lf 783720904101576748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 9371729710346070769708) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 91269867438118) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 1062939679261130788) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 127556637229126) (lf 13355786375)) (node (lf 3288637449) (lf 13423370312) (lf 3288637449) (lf 3288637449)) (node (lf 97926681115943860034904130) (lf 123157382692916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 16846225512) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 3539291) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 95667175669776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 130851011411976) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801122323) (lf 13087408144) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 9298113862040845713436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 882790748511567884) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 8707601874500905631764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 1135001672419401772) (lf 10671546511) (lf 10671546511)) (node (lf 2056347) (lf 112161729380396) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 96760781733915) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 96768163708966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 936845484885475376) (lf 1204357)) (node (lf 319523) (lf 864790095440904244) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 7527136368864564609070) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 138001863180344) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3473719) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 14362632278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 9150593966940080570422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 9076428662987640897544) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 117657408552976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 138553498501216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740300070958) (lf 6494001588452941152268) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 47832447049751) (lf 1008913529384468508) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 882790748645785614) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 6494001593950499291158) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 9003056039848619868208) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 936856485035114564) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 16644333688) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 9298122889031309770816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 6494001586253917896712) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995961004) (lf 9150359765465805717532) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845521) (lf 1130500272620437512) (lf 16040845521) (lf 16040845521)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 954870333990141982) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 9371909846634584522782) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 792723704772952100) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 7305658340891777351716) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3391773) (lf 9002902928456405270596) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 7822284277342989189172) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3211601) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 86871082516496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 136352864600136) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1062924286098341896) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 900809545336029200) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1071941932593037320) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 8560081961807954444302) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 891803996086911014) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 8707745998485074772004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3375401) (lf 135253218738246) (lf 11208417415)) (node (lf 7046733833) (lf 13691543628) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115943859833552900) (lf 136351522422836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 16846274670) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510375) (lf 7527082309176361648144) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 8265105231896812109908) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 6493893502061884063756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801122309) (lf 1134996725959720976) (lf 46732801122309) (lf 46732801122309)) (node (lf 846776247694688404) (lf 9150593952646429409308) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511223) (lf 96766955749396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302685) (lf 819750800632234030) (lf 1302685) (lf 1302685)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 882802294390292528) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443678910) (lf 936839987327336486) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1071953475719856176) (lf 1204359)) (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9150449847353957941294) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 138002668585016) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13624254603) (lf 3440955) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 15033720928) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430052551) (lf 138550679928886) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 639585917635510280) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365777) (lf 139647641436176) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 9372081019704308629600) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 13087506460) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 9150404802561591132190) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1130531059349127182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957968363734) (lf 9076590800270807924758) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 13288128568) (lf 4630814725)) (node (lf 3691372583) (lf 13087719478) (lf 3691372583) (lf 3691372583)) (node (lf 12819292319) (lf 9371909855430677545006) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 1044942876092203076) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 16912449603) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 8264925057125391384604) (lf 105564995944592) (lf 105564995944592)) (node (lf 1071978771065159878) (lf 1130511267736879112) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727597867123) (lf 6125057700878335901710) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 237595) (lf 10940039198) (lf 237595) (lf 237595)) (node (lf 8120705081) (lf 9371954882630858309662) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 1130512369127571492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712122612) (lf 792723698129174564) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 127556503011396) (lf 2617368583)) (node (lf 7046750245) (lf 12885450816) (lf 7046750245) (lf 7046750245)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 16846028880) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204107) (lf 3424597) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 7084324422609508073488) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 9372062992111659581512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 9002893888271801679880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 954870333050617872) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 666609718919331852) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 107761669537806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103914386137229) (lf 954857689941966892) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 105564659515436) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 127554355527716) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3391789) (lf 134154378182736) (lf 1122313)) (node (lf 7046897673) (lf 1135019264605519939) (lf 7046897673) (lf 7046897673)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 9297969740255699828752) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 9371954912317672259668) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 6493920523659648335884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408787) (lf 734173611149213724) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 138548935098396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 16845471756) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672243) (lf 107762072190996) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1843359) (lf 954858789453594670) (lf 1843359) (lf 1843359)) (node (lf 4094074909) (lf 9298167914032467279916) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 936845489918836784) (lf 6241820749) (lf 6241820749)) (node (lf 8523849849) (lf 1098969576328593446) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 108863462883376) (lf 1335435)) (node (lf 29140078338053) (lf 1135006073083625524) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523358271) (lf 109962840309806) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 127553751547960) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 1117015865977405536) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 112163071557696) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 8264852999531353325596) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 698134917183275016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1044912086343680012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 1144000075715338268) (lf 14429708439) (lf 14429708439)) (node (lf 1107986125593821334) (lf 8265042151815214858270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12617996332616565440534) (lf 1098963530759962638) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2039929) (lf 9076734915458884042774) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 15570108472) (lf 13221568645)) (node (lf 100617059360903) (lf 1135007169977540662) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 9371954891426951331886) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1071964473856475204) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 17047249022) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 9298276011418640646208) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 96766150443016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940557) (lf 783715955024183312) (lf 14026940557) (lf 14026940557)) (node (lf 7717953587) (lf 98966515908636) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065127054) (lf 1130517864806744072) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 66528305913909) (lf 8560027918612425900046) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302683) (lf 1134993975838007326) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 7084333445201925619756) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 8781442902787499622436) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 135253084520516) (lf 4765048839)) (node (lf 3825524745) (lf 1144019866924638272) (lf 3825524745) (lf 3825524745)) (node (lf 1728707) (lf 116560312827956) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3424599) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 9371720687753653223440) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 8560226073697495678984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 9150503880653881835548) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 792718755963994124) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298276040563618513108) (lf 130851414065166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960965571011592206) (lf 13087637548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466523) (lf 9371846803936382615596) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1062940781927301158) (lf 1826971) (lf 1826971)) (node (lf 1139548160517701820) (lf 135250937036836) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9740205138888510980100) (lf 3359023) (lf 130857453863016) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 14228414548) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 3228009) (lf 11745222791) (lf 11745222791)) (node (lf 131403519221903) (lf 105562780467216) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 123159664394326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 675616913677795340) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295474325) (lf 819744752848519196) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 1130533258238197772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672215) (lf 129752305074196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843357) (lf 13087653934) (lf 1843357) (lf 1843357)) (node (lf 8389107741) (lf 139649520484396) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1044931880975925296) (lf 6241755165) (lf 6241755165)) (node (lf 8523817025) (lf 114360350015526) (lf 8523817025) (lf 8523817025)))))))
set_option maxRecDepth 524288 in
private def p37422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16162c5858488db114423651e3881a0fa2127c06f042a0e5c12751e18d2a12428efc0f9004d47763018640a18708541cb90c2a36b1c7488445ad8b5a46d2038c45b00e216bc25351db8cf61afa387c7e50e1d241648d89048a7f138c2f5453b8a76176c29f4831923220c28ecc29f0ce613ec8dd4893924e224c1e451d785e60fa28eac6290c81474e3938796a3a319e48ca51cf86ba15e40b851cd8c8612428e5c40d06dd472610a90c28b2f1e1c1cf45958b2a17442cb51c788060b1a8e2c7870b6d121622c8484a387124407288351171211e48c8846a38317842d851b788b201148db51bf89c614f28dec2bd066d46ee36486e28e171f9438551b985ee43fa8dbc517090546d62d385eaa36718b42f551b18d321c328d7c699092107460e88041019546b635286bca3571ddc33451a98e560fa247bc91b11ee192a8d3c6790d79469635086bc849b085412651a38982468633e86bea33f130433e919d8d461afa413c82700fd45f635184c122f9466e456807ea333010409e81d1012a0ac4064482980a620a403f5197803a03428cac6cd0df944de89b86f8a32720f442d513d851a0fa2456d13d115946460eb8186a31f23b431d48299052227445f9144a31b0be487f518b809206d28c1d1830d690af615e82b107d1462686288b6a30f176c28c48b5916a22aa8c2c65f0e3d460e248913111f544de32f875e891f114c24745b988b6130c89b45b78b6e17642dc51818ace16d2487c7270d0e19a2425c84b032523d622c88f490970de445d43a18d5a019c253439f873e0f541d04835922a20d21bcc90f10950dd61bc83cd06e945fe31684970b61430e03990c2a1af10f486b517d8cfa1aea8bdc5d50b9e10e43f851798f02440a3b4c213008608aa3b1c4e30a711c0e3b486510ec51bfe381864f0dfd1fce1e983cb0fe521ee488887aa2ef1cf439f8ca8a2eb09fc17451738d1608ca2c2c5850bd545c6366871ea2df024c064516d8e4e1d828b5c7270d0e1d828b4c4350731459e3338026a2bb457483851658c9a458e327871ea2c31ebc7ae4b5b81522d6a8afc683217522d648c88b50921457683b87ad2071456e0498102a2b3024c0665157a16a0fa4397834ca2ab1c9c3b25153842a093e357824ea2a311643018605090d223648b888ca29f024c065514d838606f4065514b8ad21cca885d10b2049452610b8287004d451e00c8668a28b1a74248c4530921450e229805f092545061a083e8a27f08543558668961b18a429c4af780c20262578cb0d15ee1cec5784b0d8e7a1cfc586513d9236209a89dd1311199209645a89191049235e48b88d6a273040c29c5137807e121289ac6690f961cb42f551338d3e1af2235c45108d544c648c88b4a25f175c2f4851aa2571f2c895512d88a219bc25b846aa2571ca42f54099850a026408151298eba1f72318c19f0c6207b2069c637087e1fca067c0cf001a034a893c549023d449630584710a35448e3e4862f0f261fc2890c4330f921ddc3f8511f8eb21d2433447df8f9210cc31587f10d4e101c30387df0d9a443a282c62b2239140628085bf0a0944763e484330fe5446e2d09119903e217288bcd0d0fee344288accb11a221fec68751138c221f7a888c4e90f9a18cc38887f307ae1b5a887c7c70fba1f7c39386810cd1204e0248480902300244098810a21b1f243bb87f10bb21cca885d0110f4e40aa884c43d0fe9441e33e847ea20b19fc35f510388721fba2c4c5830b1217aa880c639041543fe10a86a5049543f633d86bca1f70d241f450f98c16147a5afc34107352cbe56e8b5f01522cba87bc44b066d1fd63e487f4a1e3116487850f588b2084c0258026a1e7159c2f550f1890e153c2424d9d8c1617aa421c91b1085243648c890c8b53149429485a90bd5366e6ce8d9b0bd522ce345804b090521a647488b290cf246c433481d82aa0fa217ac81d10d102760e1809c85df0bd417783e8a1df029c0548b2ca1db181427185510a3543a63fc8bfca1bf14b48744859a1be2162875c7c90fe543a6295830aa1cf1f2412786ab0d5e1fd2872c6af0499438e10a824ea1c31cbc33450df924e23aa86ec1770306009a86dc285061543663058590a1af1f24319871d0fe5435610a86b1049d434e302855b0a354346201844c905f22bc48a882e916322c4422c90f1089241e48a8906a19f1c9c3af50cd9a1e1bdc5fa50cb8c0e432620690c78f8e1f7a862c91b1159430e358824ca183241c48a88aea17f23ac46dc92711b5237e41e88ec90ef247c43b481f903e237a85ec889122e21423f7c7c90fdd42ee36686faa1730a1418346c58d421aea361c6c30c9a1b12490d09b124142de3538798a16b085c10c83e8a1670a1416650b18f8e104437b87e0a14b10648524821904220ec08f484f914220f648f884e9047208c41e4887923e221a857c45d08be17aa856c5650b4142ae1a090a9850a10241f450a7836e18040e550a586760e3247ac6870909203e40788f50c95220e488888290ff249c43f50a38ace164a48ec91f1239428644f909f924e2162430c8f310c124964938924a13b1024164509b9046215284cc1b7014a07345f4c11f160f213c48f883895bb2c1c5f480a715b92c1e05280ab160d425e0db85f507e2072a84ac1b90c3e10740f0509389ca1462848c6d707c617aa847c4e90a6d) (ReplayFast.packedGroup 6 0x122403281b30362092c16980e5011a246c7c65225891214ea90cc1910912015c03289150a75430e1a0836e90db1abc125481b8692452a0c8c191116a48c490c8fc28d270a3433446498bb2178429e4191832222d440d92308323015c03281b3062222d4254869310da48c47e9923b1eca114433786b123921a4401a81b10d6a092c1bd8f8b11f60b4c02a814f108e24340c8870d01ae1924406470f91fa1ad2349c0570d261c3c02a90c31fa51c3e0a180570622019445a84a91faa21b49188fd3247619bc35886910d6a021c0d9824b11fa23ec7b282d3218a20c401a912d21320394784808d24491a4e02b88b506220194254886d24623f4c91d866f0d261ac412586b505a623ec486870ea47b177c2f48538a4773ee448a8fdaa473163424352378cae1be291ac63503d9025604a828ea4633f4c2648fd6a1873f7c8618f8aa43f426427b88be905f19cc0478033053e02b4417846aa41b1a7c8d351f789ea44b245fd21f0a9921b67e984c31f99206e3d78fc280af3cf47d888b5241a12a49189235228a22fc43688bb06f21a742298057041e06c40d98fc31f163d941bf8035029e08f48fb881aa46b22d42678fcca46719ec35087b10d7948c645a920d09923f4a917c6050c8148b62718518a45710e41f452298cda1ad2913c6030b21489627684f5019a0b047ec513ba27615320bcc17902bd42660199098a44718d421b81eca44300fc902c67d090524461a08370916b3cf44889205244206cc45a81370072481c7e9805908a6488c7b28fc31f62053c107837f228a1a7445d88bf06f221b40c8823d05c203847ed881b11a200d433e8fcca44706c47c55221a41a019445a8039026e022a90bc53d09c6246604b80ca92233f5448892051231481e032808aa3a71a843d891d292333f549038918a3431a7c8d0520f95f2063c5875205916a04dc01c806701153e3610a86ab049a009c7c4c34702bd245e48b8fc51f5609747db46438c8611aa45acf3d036622d49048fd5240a24440d888f11dfa3f4c7e68f091f163d9422980590066042c04784f7029e298490b4efd89c6146a45acfd503624814488920f1dfa01547e98fcd1fae3c2401990990d2a22d27c3c06512293bf677e8f8d1f123e1c34a8059006622d484c521f918222ba488c91100ce23cc7e684b71fad486e43185cca40b486c33e92092409487624184810d0e164a90dc03f241a019404581431f863f5c90cc2731f71485e40a88c10a99485647d86b4a4271a0c8f852118b1a23d2907c06711f248367e1920b9fae09847d8520980ce23ca903c67d240b234429d52038d4a1afa8e6c63703d936de3158640972f139c04e4b919b6a36dc2f54b8b97160ebc1d38b9097172e5c1da8b8aa253473423550e78cf21afa852c6a9094d426627b912ca1231ef439387ba924f1a0c241491f8f3a1c9c3de491b8bb2178429c49199fa612c47eb4917922e3eec12c8fb2922f09841398fa8922b0be4489c6ab049524467e984ab1f9923c62e788f0921f18a43b14845908a002247cc6b1094d23ce35184a691e3174c29c415ba15e056a474c3fb2131239e10a90e691cb1f3484848e388b2480a468c69f0d7d232e22c890e8fbf1f1c89445058fbe14120e5c1b7039507760dc81dc83c706e40f147d38f7e1f4a111c20d044507360db81cc839f06dc0e741c7836e071a0e4c1b70391119e228846688d31144234446f88a211ba454c3a5214907960dc81e483c306e40f041df8372077a11ec20f0479124e22984928fcf1f043f3449588a61252431c8a910c5215e4548856913b23cc478481b913a206a40cc8e9103122f647488bc918f24444654871922221c241dc9111075222648b88889133247c44c4817923e205a461c91f118d1c9649387249137249c44d4153924e054a445c9271115138648a84e091832454468482d923620b244bc919112d203648c880c8e4b244c392464b91f2192a2e6c8e70b99226e47185cc913323942e644e19186138244bc8c109c10f2644d83c8912b225c1e4483f91320f2240bc8950791054e41f81528013205c0044815902a0022406c80d0011206640c80089037206c00451af80b246ba1d0c45b074145ce1099172a2971f2c8a5514580be45123f9c62b0fe518c60df8630a2271f1c889481388b2204a883c459220d4416352910482bf07040af47338f961cca147c217051d1fb63e487ec8fe31f243f8424b842a092a124c215049107660de81d88467084c1194231842608c2116c213045908be109822e848f0854123448188b21202243c459090d1b5e3e686d68fbb1f1c3ee47db8f8e1f6a3ecc7c70fb1129e22d84a6869b08641a6457188be15c2115c213045507b60df81ec8fc31f1c3f0448388b2120a23fc45908fd439603790e4a36b18cc8da40718d5a01c28dcc06b2371448e21c912281a71f2406950d580e64352459c459116542c630890b0a407143c2415201804e196c12551ff8ace16c28fec195004d0b46032821505ee092a165c2cb079e0b428fdc5d30a7947e64008c72a3ef03840c851f5825a040a8f9c6cd0df146de34191b6a15710d4855485590aa0f24479889a90db227443651f189c6147a8f7c62f2211439610a839721c947b62f085baa3d718d48f4c4e30a6d479e47688d5923e23528f2c1db0415162e427844682b744ac2f5815b0ae1)) (q (ReplayFast.packedGroup 6 0x36262eb85e90386070487a8521139200f41e883e3059a362468f825b1ab6092c35282751af1362614f8d891b3713ec5f34d899a6a096c6e5824b0d4a09d471b49c987a20f8c166934107a20f8c16689c91afa07040e193469afb362499e8d7c9b130a6c14f8dbc93ab275416d82d71bc527562f485df0bae17946c282d91b3527266ef83d107c60b342f481c107b2175c0e181bf1c06357c7038daf13aa0a8c28f852108b2009c10a83071b8227241708d890aa6040a6efc3d107c60b342f481c10bae070c6ef8e031abe38ec6d789d50a3e148422c8027042a370432e865504ae49846ff49d59b5e0a8c0e081c313aa13e427d8df71bde116401382150caa370424184cd04aa34b271dc3d107c60b349a04ddf87a20f8c1668ddf1c7607040e19345053e4d1e4ef9342a68307040e19340a68b356c128825d1ab249046bc534393b6009a9a0c22f0426194c01349d58382070c4e989d5004d38be71784f909ea359a717cd6f09f638ba99fd33f04a2099c694533f9b5a096c6934e759cea09a412e8dac9ceb36ec1288dda9bbf0f441f182cd1c7607040e18ddf1cea009c109933e9ceb0f441f182cd1c76377c73a933f84a236f273ac653045d397609781029c7717a40e085d70386085401384590ca6148499f8d7d1c7608bc6de4e3b88b238ec32986ab0536275427b8e5d04d239d413386bf09a2352a99fd33f053a277a99fc653267e0a7c4ef533f845e35624e4c1c1038627244e38026a67b0a746ac47df8c1a10343ef533b8156073299cc6830d02163a451c88d11454cde3e686d38da617aa99ac217042a0c12999c61d0f8206dc2fa8898a663159c2c8532f85160c2a996c74b0eb619a2995c6590c9a1d92994c5f526414c9e190932580fa048a156c5e10bb616d2154c2ad077a0aa2991c0d50a8147b631691ed0a814c861fd80a503992e7630e861f1739418e27185209dbf414c76f84af20c54c7e307874f26354c7607684a30a754c6e20987dca5bb185496e531982fa0dd2989c3ef062a4c4a98bc5c909de15f2186c77f0c5e1fc2184c30d07ae0c2298ac77f23694c4e13f82aaa5ff1e4c97f53118c5610f4875530f8d5e0922986c74106c94c2e2b7815ea613128c3b15307880e431a982c5d10b694c0e0358246a603472429d52ff834a0e7297ec88906c54bee317911ca5f313ac04e52f78d0a08ba93ed0c70d0249f437e51858cb2461297ac72d0ae14bce3e4923ea5e30a4c1b052ef8ea20dc2976d2e505d14bae319911ca5d31a1411652e78f021fc2972c86111094b8e11b82e2a5c30f1c1b152df8d121a143f052dd8826431a96dc88910f14b66252853aa5af1d443ee52d589d603a404e52d3847e45a295cc607082218ac21c90c70fe243ac37692b8a59f02dc96752d1850a0ca4079871d087a0c2a967c0af004d4b361a08372a597176c28f52c98d061212963c411258b181c3ee52c3830a164a0f2c4230c46063c3b881e5071a4b06446885ca57f1a1c24152bd8492435438b853aa5771aac12452b98d4e443a95bc56b02bd4ad612a8fe8a567215c46c52b1859a0b1c3428230a55f05f41b952ad8ace16ca1c5c23707154aae175888f9106223a954c33b046e20fc44182e4a54f44ac3b252a587ba0b22951c5670b1d4a861eb82c8a53f16442c781610e6a073c85e8366a53b0d5c449529b836e06e459052998676224a949d29309fd4a5e1fa85f7015605b40e752958d4a0922949c8c710a54a46344822ca51f159c946c5930b1e0124493528b8d021d8432f86f8a51319fc11651278152037c18b81e3224e4a1e41d885ea50b19fc941c03d045d48262649208a3c71d943af834123c50a3e14783e888cb01ac2325281910620fa93fc62b0fe106460358190a4fb197c3b2527b912621d41555279808608ba932c68b24c949de395834ca4eb18cc3f8519180824642939c68b00963e32938c24b215609321b6c0470d120db4118526f91ba1672936c04509011b56345804b090d0a3e36a828ea4d718cc934c4390fe1499e0ab8570a4cb012c24248e38cfa132c471521180924842471c04511c5498e33b846aa4c3132c35f525f830a0dca92ec4e50dad496e1a0839ca4b3131435f52578d62092a028c02b020e014292ac69900a600ac08a8825904a1242028c051235e2096412807ea4a700f4928c6890461493e1a08435073949362e785b4a497102485952498cfe13248ce5247830a428a922c19902bd490e01e80652449490633f822ea47f159c8d9523b8072022a918c34707394896352867f1f1b09341258231215608ba7c5c68b04613cf61eb82cc92c31a94489c4d10d7d2336345822e916b0ae411748358c5a46fa419c0670992022a291c03f099e022a28ec51d0ba6148a418cefd09c6173c29b446586021aac87141918602244a02bc0571e7903963a1866880af015c41a8065116a13247ea80e5022214ec382923a81cb06c40d988b5010e022402b883500ca1a9412582d3099e13242548fd50322114c02c8fcd0a7623c448d859112ce25845848f8d011a03944198831119a15342328f651f16053c4084095856a1b4404a5219885a113245cc03309ee22e2894c87b107d22e62a688cf119a43148989128906b48647ea883502223ee241acfd70322122445a84d3244a064402b86ab00b222d42548695092222e441a803f08b2) (q (ReplayFast.packedGroup 6 0x7040e1802d21ea2c9a029c00509da37ec6f789c91c4601fc17a85e907c607041e885df0386347c27b8d3521ea0b1c051400585ea37ec6f789c91c4601fc2f481c10bae070c0298d1f1a72045c0b28d2721ea146c69a8df723a20a4425580330a9a22e44678005105a02b20b2c0531c4627242f485df0a6e0f441f1821b058e347c6fd829b05ea37bc4e48e2300fe19e40e081c30d3e474489784590d7e11d49a140539392388c5e08dfb139237bc711807f0382070c029825b04ce356c4138d5880a737ec1338dfb238637ec4e48def1c4601fc02981c3038243d412d81651b9d014e4e48dfb1c0644ec02944699c7e11a46c74053939237ec7018def1c46014c03f44698322372a029c0530386070487a802b08d222b48a284910c86372a456c1c30382209e87a816488d3014c8cd416589aa4412051d1d10a6d01fe2f481c1037a175c0e18d791a8e3964725802b1c0612cc22980531a9e01fc14d8dbb042643d428d84d71c6e2d445308a630146009c0238da7104e4314408816508d101fe6bc8d471cb2392c7018d4f00a612cc01585e9038206f42eb81c304ce36ec10990f50a36135c71b8b5117b6298c0138047044a369c62c816d00fe22b42344d4f8382070c27b8d4f1c6d388e6fd8def1c4646c28d1c7430e6538ee33c845b0d9a44fc35885e90bae0f7c2f291c9234648343bd851b0e661d0c37c4e239bf6388c1388e189c4717a44e485d71c46146c6fd8d1f1a7a34d427b8d3107a20f642268445193d388e71d8e229cf306940da4e3b8d62468a711c90b1a52388c6fd490b921637ea6dfc7430fb927266fd8def1392351c6df83e31c760f64296830b04b6495c6ed4dbf9bde27246a38dfb1af238ec0e081c31a9e39e472586991a8e044c0158e37095e014c4124d4fa1ea36fa4e4c9c91c7617a42ef8d4f0d4615026a7c9c91c760bd433c925926792c9e015802f1acd27260e183d107c627241638e3b037a0f640df813302060c1c5939104939338ec17a8d4f0a9e19e41f183d91392480c18349c9939237ec87f890aa67b17a42ef85409ca70c5456d4d4f87a206f41ec81bf1a9e394c0998b26a4c3099c8e1c2711b61394e17a86790dfa195c4e48e3b1bf60f8c1ec830b04b609c41258dc69a9f0bd433c86fd0cae1afa4e4cdfb1c760bd433c8d4f0dfe1bec32b89c89a9f353c33c83e307b235f472983070cf2394c69482d91a620f441ec844d088a3052729c3d107be1a9435e928926821d4402383729afb35f46934e3b85ea394c8e186791c764652016c02d005635628e1cdef1bf646c672e8d469ca737bc6fd8d411ca639728b3c08f238539761388e1e9ca71a7c17a86cd07a20f8c16386850426177c1ec85d71ca6459c3f88e5d220a153c37c87dd0e861d4433480130461459e34f86850d7939761f183d90e3e14c41824e538d3e0bd41e883e3058e1a1435e869f05ea1b341e883e3058e1a140e181c121ea17a40de83d90bae06fc3d8844d0fba1be435f90d30aba082a71dc69f139138be6948e2384b234c2706ce31095e3912701c119022635ba6fbc5e90bbe14da6f7cdfb04ea09cc6984de38d9a44fa6efc6831b1136f636690ea9b4708941634da18382070c33291669b1314342414d4b8e9e1f72593c555089a082a4e4c54f0d7d20be2f485df0d3e1a8c29b42f585ea37ea386c11709ee2b6217ac2f513921c346a5803d1b7a0994711470d85ea09c471142f593920f441f182cd05ea36242f285d7007e00ec2c885e90a4200f46b9829f0e1a13ec5f08da3037a2c9c1e883df105d1c3601f870c9b130bd46a0482f82da0dbc5e442f585ea1c861388d6485eb0bd44e4882f1b12368439082750a623652390c2750e4238dc0258dbf84ce36ea390c113095e1c826d0c52b04ea392a6c4c5e90bae147c417829f07a20f8c1668be709f209d472c482f84ce20ba5e0ce450966394a417c82f121709c412d8dc6905f09c417a81130382070c0c88db121ea44142548d8d1c1a1c8627d882e85eb0bd41388d651c4e175c2f489c90bbe179447283e307b22f0418382f504ce09d4138890b0a420c2c014801100260f4416681130e42368427d8d889b430a7c0798ad88e431c8471b867323b213ec25789d1921221a423547218d32114c14f86c90d4a36c4706867f0ce6476427d866912062744390880e9217012c6d842f593920bd448584611bbe35f61328d3092170bd468f829f07a20f8c16689c907b22f041858dbf0d920b4c2f485d70a4234d48ec84fb120624340798ad92362378a17ac3e307b22f04185812b139200fc6df82f50e1b377c1328e0c85eb0f8c1ec8bc1139200f46be85d70bd200fc290803b0d920b4c01483d1059a177c2f282f51ab2476427d890315b2243408b870d1faa1a6486f8b9085eb099417a84fb1ac90bd633986c9037a2c9c3718909121621a417a846f044605b46d04dbf9b7e09947134de387c60f6468f8d39022e437c69e4dbf9a9e00f46df4ddf9bbe012c01f8d269bbf34d401e8db29b1338ac2968e2e978336245e08ddf1a4e4cfc13a824b0d4a36ea6efcbc11b124cfc133826904961a946a34bc19b122f046ac826904a235e487f8d5a9b37070c0df8e5c9783175c2f489c9007e14841e883e3059a36246be803f1782366c6d94bc1807e09a41288bc109f638dc87f8dca97832f0418d808515b1) (ReplayFast.packedGroup 6 0x2092390c7211abd20a6414802d045a11a46a0800500de242a414c02d1a8220a4352890a905319e41168469000a002c118801b005a350410983e307b20f7c2f2839d234e242c035824906161b3433487470e6511a602188be845b00b41168d7d1a5908b611692611b5d08b613582671bd104d6734802d105204d4693813514c6011c6948679057608b45318d39008611a432b86fb0dfa1d44897854f0d8511a633c82bb045a298c69c804321ce1af43a886ff0a9e44ba09ac1351cda1a9448a82f9003601bc2348248826b177c3828b27026a17a46a384c5898a14f26a3c1350bd2177c38285409a73012c5314d31805a3502694c02d07a20f7c693837305764a22414cd291cd104d6414806b02692bbe1608511019d04d609a8aee9a5300b46a08e6504ee38625edcbdb1a8e34a41308d309a6b365413b8d8c9a4f34e46938d2904a634c25edcbdb1a6934e669c826b04be36b269ccdc704aa36c269ace1f04c6371a5edc27704be376a593c6a521cd2bbe0e181bf05ee040a45fc685058a08ba016caef1c322c9c2648bdb00ca22fc6fd800504ca00b46dc48bf80ca22fa5edcdd704b2094c6fd8add1b712c9e59386790bd2177c5ed808b00c2019c62cc8d10a812f6e0a1813701020012593cbdb164e38625edc6790d4a021c35f4b27807a36e41298dd695df2c9c5774bc19c3e36ec1298dda97232e4413682611b592e466d882571b8d2c9e7328e19007a09b46dc4aef9cca2c9c5778b911b8209846f44b9184e609746e34aef8382070c10a8065105a009c002845b026e2bbc5a8c4d301152c9e56e8db904da3862577c511229900b6162802c95bb00f45314ad58cf21bf2565c6792339014e0e081c300a5298e15d92f694c3153c06749d595aa02ac57749c9808a143c8a648cf87c60f440de81c30196033c02182c8917f17a42ef91b9231a150245cc13b247522b60e081c3042a01cc01348a58bd2177c0e181bf02060bfc29b48458bd206f42eb81c3019e0324022851890530bdc0358915105120be31281e285eb070c0df806123ea0bd2414c5e90bbe14dc413c07324ad1c3643d88a48d832b7456546bb837a190e0df820a892b0a7c27c8be6892321140b844698d9a0f641ef8679241a44fc3bd839c82cb1dfc2d8407f9bf601fc0b28109021a347a0b2c07f1bf600140b28d1f1aa601ac12d8d5a82cb01fc6fd811302ca348a14dc69d09290596002806b1bf6044c717807f9bf60014032806102ca04246c682591b09014e3298655004d00a6341803f099a3622002c0051bf609cc70c40059cca00a400282f50bd20f8c2ef83d90cf2134435f869f0d4a1a8c1838d9b0a8100a617a8053005201fc234829b1cb111a603f8dfb04e6385216bc6530df901fe0028053042a20b4248864300fe12c425b8e2a80ff190c248805300521aac12582d31bf601fc08b8705000a0854416823505ae38ac234869500b2459a16bc1c30382014c10a82d7004e37ec03f81170bd2175c002882d0a3613dc4a9808914c50b5e6fd849105ea014c0028215105a00a414d807f022e0b5a321cdfb09220bd40298005042a20b4014829b00fe045c0e081c308b6009c01e864305af487c01e82d68c8712dc16b449185ea014c0148e65053706442f485df053501fe029802905ea17a42ef819100fe35e414dce3b0a7101fe6fd80530052064400282150bd207042ef81c300fe00f4013845b0a7101fe1348d58805301fc0028053042a37ec0e081c3005239646fb845b004e00f41348fd48053001402982150bd207042ef81c3005200f414d40299bf60014029807f005217a42eb8215105a146c1f183d107b20b1c6fb92570616124416b80f30e190b5e71b82691b650a6e01380a388b614da014c291005a00a416b402d807a4d02014c215105a028c01484b71af20a6c6dd4029842a20b405181c1038600b4321845b004e00a42488117053613dc6dd88bf225912466ac82691af101fe2f4800500a60bd42ef86790d4a093403f853685af35bc14d8fd4814712446b3407f87b20f7c90484c90d8206943c3839c80a70b5c35d83d107c6028c16380531bf6209c03f8d6b0c86045c56d482785ae04ac00246438bd2177c2eb85e51ad60a6c5c842d787a20f8c05182c7000a37ec17a864313aa209c41482691b2a0b5c6ed48299b5a0b5c6c148278d9a17a41e885df0bae19e48e8912f0df614e42dc8d4b22f9190e6fd864307b20f8c18286bb07a2028c163800505ea06f42eb88290caa198c4e3897b053602ac6da89f5225e16e44138e7490530014414882d8382070c22c803f004d20a66fd83e307a2028c16382f50bd2177c2eb851b1cea474429e46438146190c6fd4827a2fa352c37d46bb8912028c6fd8df71cea0bd436683d107c6028c16380050bae19e441791d1225e1bec01f84cf2592352c35d46439ab609446ac4491853636ca051c0050bd207042ef81c3042600f4013845b0a72014c0028dfb014605966ad82591ac9028e0e181c1042600f401381170256259a03fc3e307b2070c0df81030a6a0c1a029cdd31bf6096470a402d891237da002c9c9000a34f47118dfb0bd2177c29b853904b606446e9400585ea37ec6f789c91c4601fc2f483e303820f442ef81c3000a13b40298e03005a14dc29c91d1058e43d47068191014613dc12d8dca814735ac4148d5a805b)))) (q (q (ReplayFast.packedGroup 6 0x732672cb6f1b4e33929dfc1ab03694ef624b853aa777151c2318500a77314ec8e4830ea76f17442f08520a76b0a9410d8374a7671dfc3f853b184324d1a9d7d3a504154eb60cf8e1ea7571e040c4839ca597173c965534b8e3a4d2a9d4c6bb21554e9e3fd8c3ea74b06fc21b819d073a45149d1c7cd05120fa29d0c409044e1d541b843858372427c43f838511254b8631292e0a3fb2fe48be8b728337066c8fe539f80c2022a9cec78124e94e6e5fa917d16d94e1e9c38b36a7334d6461c533f818e4cfa9cbcb1f01be2cda934c1050f9e49a29cac409271a4e3c9a75393907a429a9c8c1b306e94e3e1a2874706e54e36113875506e94e2e31990ea9043208442f5375978645f459b40fda6ea2f3a07bc0fd01ed4e264028c3aa6e7222c43f823707564dca9c3cb1f26fa2da29c2d26919614e0e21381e2a3bf03fc8ef50a983820d0c85451f585c60f1c1c740fba3ea365207ac0fb01e94e06112818106e94dfe7a493031fc54df606f842723994da66ed819d26d2092a95ed30325794dee989937990f6214a9bbc0d51b194dd68be8b40a6e70e2c1e382e2a6e306c426c536fa02a1f4480c50c180de092a371d0c10dc54db60ce8e1ea4af182c92b536386ea23342ca5269a4d248e29acc0df176149a69ac911524d24d8a9b5c09f262503de07b802691cf093c473936980d636329b3cc391762323467f80df19b14d9618e8c38a6c745e497f80d307e630e45d88c8d063a037c9b2877f19fe188c9b15365a2f232340698bb10fda18649b1c1e3213e227c9b0c3ab088d49a69ac926922294d7e13e83e8a3eb1d548fa468d8dea1a32934c325066a4d849af8335064a2ec461c80df26c60644319926926b94d8e7a483ab24d632329b0c3251bd24d7e3c092bb26bb30e4646935b846e0eac7f15359a1ae44529abc3dd079e0dc207ac0f5004d4d5632a865307ba0f3c145837306e2011c0ba8026a6a70d14399535186e20dcc023822ea69f2a5c54d8668a69b0d143a3910ca69710f491182850202387c872830ea3df1dfc8f7534989d21b5a9a3c343004d4d1631b819b03d94d0e31b81ad03d90e16171838503b94d0684f81e2a67f184c0ec521f8f22487a99ec307262e0c2a422c3dd06860c3c03680268bd3175c2f488450a3d1a4e85a869307d14cee20e841917254c6e0219240a5ff106c97f531780d6093297fc419180d436e21e90daa5ef0d141f452e181be078a66cc18f03b92d8e5b18da719b14b2661d80df17654b0e328864d0f350dde8a38376a55f126c26a51af87d242d414486688147117405148fb91f644c48d752a5a142111a939c045090d1cb63968668a4c718cc3f6526180ca091a92ccce3018e2db292bc4710a3149561918bf4a473201468652238c6e10fc3fa52218e3219a290fc78b0cd1484e144925ca3eb1ef43db86b91b29473631181e2a387153c89251b18a9e47c28d5c71324b9469e20d8419187e42ac649519b900a345245ac0431169465e0c791918c4607828c6c1850b2945f63009320a2e71c14172468d88e61a328b3c669228a09041cd514787ba0b3a39cc73911ed45163bd87850cd144ee174887f113d44de316853ca25f125c2db5127884e449a2dfc5bf262d38362718e0ca25b186c856511b8d2248a2729c31d1ca53d1e21c92fe9e73102c95741bb896649520a9c1bb02a51c963e1872489c31154270489788aa225a6e9c3fb1c7d36ce3148db29b9710346e94dc187fe372a6ddc6331b8135be3028dba95df019c6b7414182822bba73ac03724c5387e31a8e1e9af30dac6bc4d678d0e359a456c45b1159233602588cc9cdb185498d4e5d899e488247cc07311f1396602591729c974b841524e3f8bfe4cea71dc5ff0b164cea71bc8b3236e0b1a717c40d030a1d741b94e2b8c5649a2713c3ef0646111a711c5fb2641369e2ff8da69c3f10ec08081ec9c2b1ab42d384a69c231d5c2c94e0da426146a703cd771ae617aa701c1a9244537fe88d81e09bef078c94381209be714f42e986409bdf03540f14de98c6e10fc3f84ddf8eae4b0a6edc19d086e0e626e9c7510fb5373e20492a506e1372e30081cc9b831c5c3be87ec9b77138c2a8851e9b7319fc1674db58efe1eda6d9c6050aa219026cdcd9b0a7936c60248585259136be37b91129b5b1c443344da7814e07326cdd15b00da14da6cac77d2355363e60f8c9b063a2c0a6c6c43f2399362620c831504fe111c1e48d8386fa0b8a285c50b0a2617aa6bec6811bc5075e02081d7232e46426bcc15524ed35be26388b89ad71a14161822e9acf012491c4d5f8d5e09326add2090c5a132433e85b92442182c2b3853e9a9f182c271923e9a8f019435792729a6334c46a3827504c63d026a3cf4f04b63d1a698ce931d2a097474e4d2d9e723d0412a8e949a531a0489b4a638a9e1d8a485c069035522fe0d885b49053018429c48258036451a390c4cb1bbd08b62ef83d921d504d62ef83d90fe1013e25f8dde805739a409a8d310056013c13b82751bd1013e72e8dfe805700b42f483d10bbe175c33c822d08d200146a088290d42242c039806b00561b3490690e70f621f7437c854f0a7100ae0168d410056381c1388e26805700b411684691a82001448580730e42013c01547219be609c4708404f89524412015c699005a08b42348d410e4200ac002804f00fe) (ReplayFast.packedGroup 6 0x4e8c9ca40fb81f6503ca048d0f03fa323488b888118712a2e35e91330d421fba440c7c90622102421082371762037c44083af16da4aac6e383ff078e0ce49ec83e9109a0abc853816106dd220606f8421153a2a7c5b783ff1516063c680862f21d61fc438286a70f120bac440883d214e37046728161013e1c4433482270dea451a545c63303192106030808b001a040a0c6c42303ba217c42e8883111a0bac8fa870527bd05c62b885ea81f7503ca0483111a1e07f40b8934d061a4a6c186934d03fa21040c6830d269a07f421093ef01f6037c0c78a8b16d22a341ff86331b5a43ac9c68705272503ee9a689b3136a18cc6d687f10c9e4e3407d81b3173e01f475a539385d605849c98880a81b1c1497553ef88424fbc06f81dd10be2174441888d05d647d4382876b0fdd4fbe210934d163e26cc4da86331b5a1fc43b5940ca53727e44fd8c0718662e0c59b8423031e188c1ff941103c132260b0938c90830c349a68237031b28c45178b9319122d049be83ff282105c61889415191a30e411b941900623442050cdc1160e046a018c18908421efc1a78a99152a4e645b68bb1253620bc1ff86010c4a062c0c6885b10be218c41e88831b82429c6d393ef006202840b08815101a4e340da862d09c221042e681710ac615dc2b985b30b723feaa0cc2371a22502e2109399176220bc42f885d11062234a0582eaa82f1dac3db54158622504e61c8c8d046e4d9e210939926ce344467f8bb110be21743ba818f110622348fa4d859b0e36141f4541190b620f48538161271a36b63198dbb1b5a43aaa07c1f5281150361ff938d2742058419c90a7071e222c426540b8fca47d2a04c105066932ce3fb8cb2a80f0d141b85405a7424512a01c3410f020e6a9d9c70521d5344e06f84232806344c9d9885f11060bac382938aa767037c9be81e31a0618649d952ab8c664aaaa01c423075e0794681862f25571fc4875876b0e0a4aac1c5540180d202629ffd2bb261e1fba9fec06510d94fee18583050d564fe6032824ca7ef3c6475f81071e994fd641e81c8a2a701948a953f388860b5a9f8c7811bd14f9e95d93e6a42b203c90a53ef85061c1c17253ed923616ca9f5d30f21aa091c03785b6a7cf4354981853aa7ab0d049d090ab0f964f9a9e1c16127d548e691c8d0ea7534f0c64852558f261fd216bd25527aa18549f682d6a74b06240f05255a74a49549d293a927aa103416b841f27e24fa43ef8dcb17ea2db467187510db2029471d93d310a621ec154821b06e20d049f753f185ae4f5430893ed881a4b5c9f44b7b96f6388c5d353a987e20fbc59553a5864a4f5420687c705ae107c9f687512162372c5b68ce30de60fc46d3884d107a427c4508447274a2ec49708c3927524fba9d2ca9b152e4e949f7c3ab19194e961a093a4a7db4fa416b53eb813e071a374c5fb03951b968c992e08c8b1ba432286e4a7d31ffc68653e7868242ac21a87cd22cd4d8e3ab9362a7cb1d5c0c28374a797388c67a53af8e0a1f9a8a3c409228e0dba934c07703693ce63ff8d1299cf1b643ed42d785ae30fe86b8d108c8747443de42d78c8649a408282d706824f2c3a8840d1c5e3ce41b9837102c2084c8bd8aab16e630fc67b83f10bf6072c429887b1b961f7436c86850c22339c0539313275e2fe28bdc78122f61f729e5cd17187a10e47a38781063a106c681839d0736067411a8bb501be4df442f888305d61c148bc42d78c860b5c9ea93438ea239b216bd2ff0c864f543a8840d05ae324c5b98c3f26862fe40528dcb0fba1b649bd93c6a6870c745b983f10ea242c46738da71b7b20f4450936085af4f5420686430ea249a49e581051b961f742e785d70c224f946de81750302082c069843f26861b3485a82d701ed36f61ba83730d0a0f546de86fca7cb4f543218dcb020a1bcc376820b01a637a43538777269d1c360b08185039617ec67a46438e1a0d04321817d08160dbc9348d0f0c2a076423492dc8e1b1c3468852d98e36009c8ef92d88e1b435c38653e386de0fa410d827d05494f3e1469348a6bb151c9934d0583ba078c0c786191a0a125c29b470d98724f3c97f864302fa4f540f7840b0c2a076404f92dd0db24f8c386810506664d949ae53e3a7aa190c96e817d03de102c30a81d905824f3c61c9365020a2ec49aec0df1e92456c035935ca7c30ef417153df8ed61fd29eec6ad0a811c365c18b7b1c4e1c3498953db892e13529ecd09f01be4f361c285c703c54ea608293a88c87190c6888105279a082a9ebcc3919fe2ec4671937d2326369a9e6c341033a376c06993c9832236328d3d0af221d34568da933d0d5e0c1a321d3cd1a2a49a49e6864327921f7c92a90d719262dcc5fc8cf708320fc4223884f1c452fb60b081850396071c2fd80a517d9190e19293cd1a2a190c5b64d15a1ae324c1d68d148c87102493493cb279a4f546d781050c86435c1f88ce7234e162c6d353d5a4d2343a9e6d3cd24d24d9497f8d0f16da0fc49ea883d11424f3c22353d58fbe4f4e5fa8e2319e14f1e308860d278d239e21f86372576239c91153cda79a2db29e8c0a717d14f3620492691a1e36bc9e693cf991a0eb468653cd87e24d9497f8447114220f46d38ce2a7971f243e38d16a793435c68b53c787e22d8c6d38e2317c94f161f88da6a78708dc61e53c18bf6)) (q (ReplayFast.packedGroup 6 0x293a5f6c3fb06e20dcc10d816117d9509605293b584fe0a925f6d451038d293e0db898f00622fb465a8c1317aa1efc1fe917d014a0c5c13f884d10a621ec152821b06ea06040ba93b506e20f2c5278a51020a5092a29c78107394ed619c83411126108463b4bed83ea00c461c9453276a10cc200898f28b209fca328bed0682515c5da946781be4ecaa2bc38517614ed661c81f528ad2fb605283fb0062213443a8bed2769519605283fb00620dc41b9821b28a22fb2a2dd4311961263e4c793dea79745f49e553a798264e9c61e4d838f82360a4c7c1f528b6516461c9465131e26cc4da9460931f10cc13f83170eba100406f93b328ce262c4c79460a8cf21d442683fb014a518c15586d922254ece213909f10fe078c17486192765519661c875d006251245d88b6d1a224b8442d883d27a5518e1fd8e2316c551867a792eaa8bf1dc42b2818f0b41516e0fa9459176230e4a2b8d0f28b60d047a3945d96da45f4426909f26fa33faa2dc03128a62db41c2c3fd0f7e109c06f827f22fa21341c28c8ca8b300c45fa54578062343ca2acbf528922ec45b6917d109a427ca055453862e2fd26c1cd8325c151469bc82a49b07216c42f88171106360aa27c7e70ed61eeaa26c1ad06dd512e1368fe89247215c49146e58dca45f2a24c42708522edaa23cbf7014a2dc2751ceb11d4609b475b5445836e2152a21c85f1076046c79bc2371e8609ac79b5441a32620baa1fc5e30baa16429bacc3d166e2f0c9ba80a5287b214c43d82a8a877324407e8c93172650e64268429213e4b82a1bc853014a09fc43d82a4a86b0294777543386360c845e15431a7d23442a17c637215d4c8e461883b0a06047c26f9322a85b1dc4a15c5651bff188c6ff4f4f8e223d3aa12d42504154f061f893c0a853456c005914ea84f0c9465853dd87ae085c9a68daca56b47242a04fbba7ba3eec95a8ec0a7bb4f74131826f1f5123fe48388fea14342849705425835a4fba969c1a125a5508e3e38de901a618dc35391a6a843041c75d541f864a0c6c609541d81be4dfa018c03127bd4f86217844ca5434a8422653dd9d4a095c75751ed890e1b5402282c680631024018902d885e0c9c2264c25a7ba1e5a0c6c6ab0e3d00c60fa8c25086600c46b2818d191a2a5c54d8dc78c6643ac3f88711243d06366128409086611340fe8bb106f64ffc0188311081236bc3e38423031a30e406f82371a1a371c1d783392555371e5b68d0d19c60ebc0538f111b8e0af27a7c71726593596204875b0de61f6a0c6c311006210243a8830d23da1f7410c85cf1e9e27ec54680df046e063c0c64c25976200c48168c25089207f461c93e11a22037c21392e110b6217c41e883b110632341a08031081236bc3ef83110f8e2db46788ce3014e369c2fb81c902360ef40b082e306de0dcc12f8227055e0ae43a58d6523c54f868f68219068228c47a7502d976234448168c24a3db10243a88dcb05760dc2816c031081236bc211831103fa30e406f92e1046e216c42f883d11062db467193e11b4d3d3e20487511b961bcc37682bb06e20d143de86690d421eda612cc2517613b1612492bb24c21a94762901704ee40b2612cc25081211342168c8c984b0dec6128031046a435412492bb261e4c0c12392610d4a01bca0c8f4f01be47b461d87510f69309661294191a1a0ebc7f182371871309601881fd08121d4485887dd0fb611342e785d30bda1bcc37683d506e605843db87bd0d421afc38f84c501aa3444a0c8423105e216c42f883d11062db40e5941b077a4b8c612541b814e0722a0cc31b1871131626285409abf16dc0328d5e81f70ffc6d3403181f600c4217843d22295056138827504b63fca018c0fb006210cc9c2d3851a1d429e1ff90a6a81f126429d4031a7e632c407d842d006208d4a07843104924c0c93086a5176230e406f831b1e9d50462b687790e8e4d4aa05d2e11a2100c668780fb086210b46468c39046e0c6c0fe80311a214d9e0d885b6806330e488b8c8d281600c49b3540f889203ea7a5c40902fa4cfa07dc0fb21ae3d2c88a5385820a4e12a04d0d7222d3b662568ed89e9703ec1938f4aa80b0d041cc492392461f4a763cec70fa23b0a9f7c0f7246903ee07d93dfa7e632c207dc0fb1e9710242264e959d2a3bbc08a8f4aa7b34e5469982731a914f262e785d30a814e566978ded04ee38028f6cc07075e406c3b891ed18654e4e74a8e8502163af294dc4e30a8143fe2f385409e9f3a549bf82771e9d3d067578f41020e3c3a74ec25f1d2a0b847624e918132456c1664d9f892e348e31685369a0320f46e04ce587ba0b1a5b4c237191903ee687840901f608544138b690682503c672839d0d5e092c00d806b00ca348c3c08d011b3e2a2a680cd010f920d0420493a307d2487c15793570d0e4e6469a807d09b2331a69ace911d2e09b474e4d238682102469a8d230d7a367e113867b06e1348e69a83410812348c3d893a3005630e45d887d101be367a69ac341081234049d191171a470d04a024d0198722ec406f8d351a4533965b48d0f01f601bc1cb90ff122a440c4404b9fa1ca4f225b4c0fb1a1e092495d930f0d4a1fbc440c7bb222d03ee07d8d0f11020d041cc8409036206b41b78227055e445c3e48a8b17b60fa2440c34107361e141cc8409036206b41b987b117b6) (q (ReplayFast.packedGroup 6 0x3c1a051c03116b6041406780790fbe51ec55083fb28c6345c429887b014609f413582a4814701e420687c7216a1f6c03b87df07d20da41b580790eb61d2c018947b05ae39d49e78aa501aa03e417b811f0a8614dc0518845265a013424c847e86fb34440fe8079081a1f3c7479113219a51f41be8f1d00f2103474786110fba1d2c88986d90de20b5c217844d03fa07d43e380310282459c10c83dd00f21f7c018947b05ae04148b780d516f62db21bec03100f21f3c0fa892b1d1e103488986110fba43343a586d90de20b5c217844d0fbe51ec0fe87c7154206dc1fd8b7b01aa4ad41be821907ba345c091854309c6146c9dc84592795345e41c883d28e90df63e08d171a3e32341f482ef084a09f4741837d24f5345e0d98d16a56b00c40fa947b00f21f7c0fe892b15422dec06a8e8f081a444c30887dd0e961b6437882d7085e11343e381050282459c10c83dd22dd49e601c9206a2df45bc9dc801327952dee08d88371072427c41e8b7b233310ac417516fa2de03249dc80212795459e93c919900560fa2747c2d7085e01e4206844d0fbe24ac01881fd020a033c5ad8bf51d1e3a1c0d98d17256a459c3ed52b5868a0ce4646842500622d6c08280cf1ac61f0403c875b06d23c1c14c8f210dfa0a8632b87991e4e1f943668f2285330a8414c8893109a51d2747c031125604140fe80cf16b62fd416b842f00f2103422687df28f62a841fd946310a620ec43d81230236150c06a92b50fba1f6c2e785d311e24d7c8b3853d23920d1474190b7191a0e0474752b580f21d6c3a5803128f62d6c08d80d50246150c16b842f081a11343e392b507ba0f8c10b828b05e64f8c29d818102ea116c96c8692a56b01e43ad874b00622d6ca3d82d7085e048c08d854301aa4ee473ac71b0e2a4d3a550cb41075e2dba495c03103fa07d416b842f00f210343a88dcb154211341ee834122ce39d4688803103fa01e420687510fba18445ad8105019e3c7416b842f03ea00c40fe945928f600c403c840d0ea21f743088b5b15420d041ee85ed0ba6173c6e586d905ae24ac8ebc87b04d60aa273ac03100f210343a887dd0c222d6c08280cf1a2239d4743516783662b741ba4e75806201e420687510fba18445ad94590bda174c2e78dcb28f60b5c73a892b9256214c42f932116822c7c2128625105e078406a8383275e2a9273ac83b0246046c2a180d50c8614f268bd489007a0dba665c4a91ce92fb606a8aa5a56a0c3a530c30f23924a6a03cc0791a1d13960df87c923ae034a03cd3df03fa0b5ca408079080210d41a0803109ca2fd488b8b6d07fa1f24052917d10a621ec53085df223a1fc417c8713280a06b4a4492690026004490f4a61880210d41a0831105de4f8c0d6940489cb01e420083410062298455087470eaa0b5c21a8341154a44f427282d7051a198c330802b0db24f2c36b4aa58e8e1d541a0843515362a5c8b34aa1a6a20dc433f87bc94c3520416b8079080200c408280cf16b61bfc1888bf514c239a454ac6df19c529861a08435227a2a6c54b8b6d19c6520c5f686df1afd1c3629e929b0a9e01c203dc419088d01e69c2941703fa07d403c807b1a1d062e33f867b06e901eea0482d680f30b5c0188105152a2a845528bf71922511c5b88bb50e1a01e403d807d0846213466590d7213e345c417862501aa035c0f081890316063c4088a611a052a5616b90d7176251646468d11006218942128105152a2a645b6939b014a01e403d807d109a331c84f882f03c2035406b81890316063c4088cff14c322dc24b848f27da29847955417a926445416b90d7282e526e88b8d0ea82f0b5c86b94171a1d526624b93eca82f07d4a4081fd06222ec46468d1108460b5c018862517ea2a6c54b8b6d2736029442688530142427c492883b01aa07840918189031e150c67f94110c5a4fb424b8cc70a8e338c271853d0e0a4f2c3f38755282d4fb631693ec97ab0c941908bd4a6034c0418454978cbe195c3cd50d988e24362a4ac32117ed524e86b82d6a9230a2c97c548f89d248faa46c62f0fe9522e9608388a9130dbc934822ea90f1a1437d54858eea1f9aa41c3410eaa1d1c8b3513d8f9a44f29e5c7150e3619a29b1c5670c1611c42c7470d87f600c49e5870d26c504060808e1f28f201bc1825481a7be0b5ca3fc40127c151f60528b6ca5ef1f2c97b547b86422fd2a3cd47906154cbe8b780c9002a0a2c9979479860a51de355824ca8eb4f4c5b65473881a4b5a8cdd239196143ce30590f297cb466c61e4b5b96b62cac0538be49e731fec5a44cb399663ce29c9d0b528453c5e2a18d9e9d2b4e4c74a8107021e3c5aa11c615037a4b74a1186cd01a54e2630891130dd6508a5adc0a516b54dde0c49376a3374e246094f399a2e3ce465a4cb3a3361fec659547197f21fec5ea546f8ade17aaa36d09f10fe07741718189046a0e62a35c54f11f145ce11a9172a7570d0421c93aaa8d31a141b85279a4d249e41b752e788724b9a934c36f0d120dca4c7c18924d10b5e4c782d7131e32c28cdd19b196d5196a2b92e0931f07f44c7545790c20f229afc3710d0a4d42976c0a90dbe0aa2527c70525d9263e5b680311872293c206898f0fbe1f6c3ee86d90c22515c5fa4beda6be2fb2a2bc3fb014a0c5c13f946305574de415553f3846a0e6a527cb6d27e6) (ReplayFast.packedGroup 6 0x2f3c60380fd16820fe444a415d82aa014c082833102b90b7e428888906c10576a19844d082e10cc218815d0dca40646f387d1170608dc1e4937f1fc60b7c7624b83978608749ba415582aa32321c6c07d1bed05560298c6d03ea2edc54e873d06765064649844902aa0e34210823727324aaa1c6cc3b17060c3421187b718661dac123c18f0c460e3496081e082ab30e411b8421222e2ec4123827d02aa4c3c12486a50f6905563e8802b222e00c46e48ff507d20aec7d5835f1ed20554a0987b70ef20d32649c44d086230e45d88237283931de007834c98db014c5db8c39063608dc80c8ff708924c3c12493ff0d4a1ed488b4bb7874e2a72029cc8d00a62eda612cfb717f308745fa4bb79a1e1cd45b68bb3953a0fe41d3833b17ea08745d9917c912b0874a1b43c987f21efc19d889507924aa4446909b07161f948fe4bb3a5fa2142372c03118d62cf46008b8d179631b4a2486e4954350ec603415d80620e9c59e8c01171a2f2c63681b707f6037c13f8d8280a70414029820b154200c44408105284e057488a843b09ca18dc069927702b20bfc0f6415d88760a140df8a9f1bda1a041f4872b1af249dc0ae81590ece003c00b925128f206d4163808b21b2453a550c053020a0cd45504b7ba61e092435286590c9a1eec3b04b739e722dca555cc6d0ff63142550c053020a082c550941f0062220488a93ff1bd23f8c8cd87b12026098c12b8ebb24a63eda550c053020a082c21f91149103220462583b118ed22061d383ab18a10dae11b83a706763d246f38fe31d8a0b7c4494053a05a07d402940a1a17a0d92029c36b089a014c13e831111024ffc55080a118792a8661c8c8d04fa0c4411b84210f7e2a741fc83a71b8a503495448819a1e323461c9449046e2ec4123c7bf0372037c54e82e307f20cec940405386d611345508053059e1a0436c844d062200c401582470f9242d41f4872b24ee1d840128dac848f00c40828c8d1102091c61c82371762037c54e83a71b923d0c1f48103003a49da54ec03118cd22066878031002e49dc1f485e30bba30e4440806900da16cca094053862204145508a9d27fe00c45558c390142456c02940a1806231ac64893a9176a0cec6894053953a4ffc3e4803100a6349c1f48d7924ee05640da4053820a2a749ff87c9013e00c403b81b30072022c02983e924ee057400e80cb21b21c0c5bd8b411726037c0504b7b861a4e64a2180a1270d014e2f28053229a368486c876695ab1d4c3344aab8f92005c93b82bd0bca177c6938b910fe243ac0d880670e4e1a9c2d9879b0f622f0254ec09f006204146878a9d2606456c034806d00c2005c693927707d2504c2f185dd0b652a760188c8d187208dc44082471762037c79b8f4301420e9c59e4881991a00c400b9277153a4c3c12486a511012a86018810524a20034007800b020649dc1238c8d18722a7611b93591b090dae39a803107ae10cc218844928322a7c36c8a9d09da343c646836b058e027c92c89238c020ffc4918dc086d704142349251007a0034005824702063d041b58237074e300254ec031153e2a749454a9f859a0b240219250953b50640828a9f001a002c1238103153a0b1c1668689007a1be47a0836b0d9a3a7461c4a9d820a2a7c006800b0206091ca0c803900863eec16486790df213a454e4a9f8062041492882c70592453c0658681002a025c37c8a9d8cbe195c36680310ece091ca0c8a9d0f761afc262862d28252a763d8879d1f76159c89b862d036222e426385b29257022c0da4845803e0044065482f808601041b7437d87de0a9a1b5cf1528423d22177c71324410b5e2a084970ac10a863678540806300c49ef429986e6011c1b840a3a6be1f6a018c2d721ae00c203cc02100260322018c03105ae01e4206842f03fa028c1a087cf05324d7c3ad82a105de51f486642ef80620b5c03c840d085e07f41a087c726be1d6c150844d0db238bca3d87cf00560bbca0281ad06de086c41790cc85e3189421581e085431b6437e802b22790a6603c80a312560b5c20683411c5e10bc3e3844d0fb64c1c3a5875b0b9e174c2eb91e305de0bcc17894050736069461240a3925600c40fe81f500f2103416b87df06fa028c30891130de21bac3ee874b05322edc5fc8aa91556324c67b8b73084619a403e8e23199a213427193cb0a9e427c68280d5281d0a6603c840d03fa24ac1be80a322261f3c866947d006201e43e781f5125610340fe837d0146444c86686d90de20b5c217844d0fbe51ec14c82a106d620be154887d213651d21b5c25504de3c448d68f1e854301e43ef8031028211a4646842506d6043c150436b9faa09541378fef235a40ea150cbb1288251d214cc0790f9e07d4495840d03fa0df405186110fba444c866874b0dd61bc416b87df154232341d78a9d053201f42a78cc88533323421283af153e0a64334807d01aa1c6ca078cc885332ecc679882f2326388a051cd1100622d6c08280cf00f21f7ca3d8bf501461b6414c836b0cbe0a821b5c6fd15aa1a1478f826f1e0d0a66550946323ae214a051c031020a033c5ad8bf505ae10bc03c840d089a1f7c3e387db260e1d2c3ad85cf0ba6175c0518f21191a109414c913d07d20bbc1798f111e461f949a78f2704c61a8478f429980622d6c08280cf1ac61f0419c83690532))))) (q (q (q (ReplayFast.packedGroup 6 0x44d2910c27f07ea205a8fec3f90fa50b5e31682d7226d47ee06081d886af21dc40b8357054d2a566878a9517e9475e1b58cfe9b7f10446df51ad874a4a92791d0b508222a8a553caa71e46465e20883e8a2df06c46c651678a6247c244ac3a5112944a616386cd222f1a1437c40a187ee0282682c0d51a0902860508b72a1b7007c00c8102a19b10e43198f410e221fd285ec6ed0de6487a811c77f23013fde1d284469f934fc48cd4f8b88424a627a0c6330cd2487c38b87f49e7f1e4c8c04f3987ee2dcc85e8aaa8e631cc42b7834c9e6f2a7c3ed4f2786920e6a792c5cf23f5247e48f87ba9e471994012834c9e43007400780ca8e571cac5f24f1f8fb63c4639a836696c70fdc5b98b629d8b1884a424e9d8db21cd43e94e8f892e136a73ac83d16e539662088dae909f213c5b94deb833a48d26f3c7870f75352e3068d4a9b8b1cd43ed40a182da02826d0c03901953616326871e9b0708d41734d639b2a32ce3088cb2861f0c3c3f34d1f89c60be494d946b0a79345e3a787b6861f1c141874d1381a60bfc682c19d1b1933de36c930682c718343ee415382c6054a679c241061d333620387dc99671bc43a687d8992710e492a40e58c22444c3ee86eb0de203921aac0a504fe0d5442d940a991f1a8c3344c778e9e1ef2635c74f0fb1312e2c187d898771b643ec435386b20d4c89482a496570fd45954c258676215471f4be58c1a1d921aac3fb036e20f443b8817038e0d541524bcf88724e725e1c72f18ed2ede17f8332968310647134b3d909a2144449888925e10a4e149889296572134429889310f60f1c1a882a4953b09fc9d940db83ea036a4c7c6850719228e11f830490e30d1c1f4483f850a42cc16480430db719fc11844e58e8a452a175c71d21b5036e06d8d0e84230f0c152416982c2263a06dc2eb09ca0c9c86b805317622db418888a306f6035406d80d717ea45f4428888910a621ec41d884d213e02941ff860103721efc0188c67043a2edc97682a50db61f44671821107860f1c54c8d1106ce18940b0816302da05a40f08811102a33c40c4884909c2182c0c9889b036a16642b18077253e048c72c854300ad13961758053085a00c422683eb079e100c438883f28f62fd463380a509c921c65b690d7176221c4451cbf522fa213484f91991a2121c6a3d803101aa0c1418582350e0a2fd4633821d176e1b7c67188a310e2445a451d47b00fa09dc0878cc70a9e408c9448fd490e300c45fa80a522fa2134429892510e221ec633821d04f20a9435983c31a221894a27483f967a113420188a316550e3601e823085d707d46878b6d00a6506454e838d18720bac891860107f22ec49cc8cff27ae3434213937d0c461cf442d883d123a37045b98bc285d710b49ce42e785d60f0c173438d80a620fc54e8c392832041419894490c020fe454d8a97176234449cc862525c2216c41e891d01f637045b98ce3013e33c4305838d222e1b6437786f50fa645145a04bcb8f0e06942cb88270b6d2f0e04f8cf10fa6182c36c838da3e246c42a1838d198d20fe0fa883e9153010c118483fa832014c216803111522f0c6358c3d16e22fdc5da83f7036e2cdc13f80df084e21d443d946d213e0ce40f185c7107d2f0e61c945522462ec4a2e8bf4976719fc1654b8384d63cfa5bdd0d90bc244925b7c42728d92d0639a87b6966f0874a1248a980a610b4868415d834a18b48c040fd967a0ed45b7405380a600c408280fd02ba082c20a934b2229225644a88a8955705b49864aa18ea61d1417743c98cf61d9a0aec0530062100c22583c900a6112c201803102ba2cf45a08b2b074e228e190821d1f6e4a44974936e82bb3234029844b07960f3c07e840302ba228c2018bb29147014c201947a82bb00c40828bcb064202945c18f150ed24cbc7db800b007251e475d826f04aa404c7f181558d4a4c5a07ec05307d600c408280fd283e22040ae8c6b187a32449d48cb50842111c44f833502a92256451844682bb014c07e810504160fac1e5833502b90e163a987bc82bb00c4a0f8385191a220419d815d0e6a2dec7f18237274e304c5f28de925fe111c3d888a12026221c12b8362870b22046258c01070a2aaa07ec0530062100c22580fd079331ac64883a7112903f602984032866112c01880fd167a2cdc5a08b2b084208dc1d3827f26fe3f8c6f383c911ce4e5a07ec1f501f90e1611b93ff1fc503f602983cb080650cc1c28bc3180e2f3c07e8aa1172609fca33884c978750cc5d94385806230045e5838517192dce1fb85fb02da072a44acc6b292a2fdca2384e5843a3c543b48fb686d7108c8cb4155884237ac9bf80d506d504061da8c8e80a7343c0188bc311020414105815500a604045ea84e5032a22545ea803128e208745b980a5176e1f4461d44e5a6de4ba46128c66820300c45e18105041605540809115032b10ec27280d31bd20bfc3978d8d032a0d32080c285087604025e1cbc31a1d31b6350879c98773c943b48fc897870554217844d064e0c445e14c3382b20d325e1cc8d17662a725dbc0a5287a45f25d9cbf5043a2db45fa8bb3014a45f43e8943c97072edc6464155991a00c40aa941f020a082c029833502b922560188aaa8dcb012c7c5415d910230e411b8fe3261e092435288e70f6a32ca0aacd0f00620554a19815d1896) (ReplayFast.packedGroup 6 0x36c48543bd83fa00b2147c01d068e0a3a1c9cb6918710ade21f81bd0f92104c9c9424383de00b20acc39302b1040620c8894805b0414080820b0202509c01680310602090408280d3087e0adc8cd841104861f2421f81bf0f9e3c8c2088de901a62e7c1de88811fc61fa480942439516483412147e984ae098c7db8ebb007a1cb21dece590822034c6f4819d1bb636341ee87e9059248341de47e988221cb40098043217a0b32396d25104621a143ed43bd9f760b1c01c914e856f09040809427005a00c49f8888120210656201811b88661132080c02d048210cc868830081fb4e8c5e1823081b7007400b810280a742bc39685ea805b06541808241020a00b415b82bb01b60cd4029820a81b700c421980db260e1f6c2e7860d0d1245543f8402d820a2f541058241086649d45ea830101b60c9c0ca803101fa00b4120843327fe3c7c6338a31074e0402016c24106020c9c21980fd27fe065420180db1e3e1f3c5ea831100621f2408290db0c6644743538711005a175c5b68c6702361f6c37982b307d22a9c870411b8c1a39645b1884d020a50a406a80310e6a1f54167827d0132005c005818702362e2c1d393b3180d046e9ff803116b6046c5b1816d109a4ecc616411b963e2e345c99255174d03f612081950602100c06d80310f163cec07e864f0d9a4c1c5f287da81fb0904180840301b61e443c580fd0fb61bcc9a740fd848210cc180840301b61f243c8819517aa0c9c72c8f1f1a2604146d78f3b0fd200b430685ed062200c451880fd0faa34d40188b8300ee06c41cc83dd059e027c08d8837107220f40e68b63077a2e349d98c00805b4c1c01686d9005642d2518d39914613cee97582409b5f1e443c58e59080610cc86d94290c6644743888daf059e1bcc85e8e3f904a00840814daf87ba50041cc402da34e4c1c0168d269a2700c4125806500d6344c5c18d35a5920ed45c680df18012e0e69a82771705344e9cc8f3b1eaa09bc69a4bd58602090408281f5066a014e689805296b73da47ba82571ec528c67a18f3b04ae3d52123c5350a62134a0cac241020a091c0ca8de9041506561208105048e0cd418087810416014e0188053082206524dac6330a564472123c3010806090421980310f92036c5ad89fb048e0aec1578231260e1f6c00785d70e860d341f44247848210cc93a83010806090421980db13f60c9c0fa8b5b27fe00c43e4876b0eee26d469390b5048e28c46d6424784820c3401882471b5926d612087770602100c06d89fb006207d45ad83271cb204145ea89b5146328541d38a3097ab09043bb876b0602100c21980db13f639641868031020a091c4da49fb8de61d343ed49b5880610cc3e48bd51b5a085c85a802d059d091e4da8a1513f628c45468427048d2f564228da1004236b25adcbcf04810c0671f8105041638fc01883011102041419b8bd5048237a406986a716b63f8c6338bf91f6e4a24115803d2026098c75d4b5b887e093498b9344860338fc082820b048237a43c893f101a610e471f8daf16b631a41e6819d26d2376c1808d8c98d306fc3e490b527112d6e082833700622f545ad80cf1e2a32c41db83b118d13c7e2198407151619ec33c87da9d8b108c1d382478676091a71fc241086636bc203844d0482041471f415982b21cba71fd0d7066136be08280db0416014c06d8fc904811cbe397834c98770cec59bc423048d2cae0db81b9163d21f6306858e894b1d5c92f4353836e2cac1a981ce848309046884363881e4cfa120c0310482319a121c67b0fb50906120836308860c9420f83ed2862445454d8a970822352c1d88cf1088e227c450909f107a2dcc5b686151cda4b746df874d0dda19a443e828503de2ec431281e12332062406a871b04860c2c18484350d621abc64685b723ad090e14292dd0c2a104416081d925f205ec0b981b3004e090c252487d8762428243cc4a10b6d12962528074884b109476245bd81be37da1e0c42925c10d8e65881fd0482100c5b683f701b636bc6718da7109a427c1b181f5176210ac5d8824108064b849f08c3886c72db41fb82410806036c6d78ce31b4e213484f8327187210a49709276848300c4633824107da107c221947b286244545fa821d0762111c450883d10ee221c1e08e6d25ba1cd436c8363078e0df21e0cbf516da51d405293c70e9e30ec1544355a5224ba43ed4241848207f4658424180620d5459b8c672936516ca3d8241191a0cec1d3840716da2fd41fb80a5043a3c7c678860d260e1f7436c873505524b6c1b14241880e2db46868bf507ee02941da821d0482338c71f885310a221ec4448e4b05521cd4673424197ea08741da8b6d014a0fdc54d8a97080e10bc30891130dd61f7436c8735055221d443c887d213e222484d8363039a51d419c83c10b7a447c1208ddb07324e945d84f1f87ee05b416f8e22966f51ec0188b6d18ce32c45fa821d01b62fd4052803118ce0fdc2038d4b19e24f4c0b6885310a221ec44482a9054a1b641e38f1e86ab2cdca2d947b0f8200c45b68c6717ea30e4214835524ef07d45d84b37a8f62cda92cc4072431495619d80a0966f00c45b68c6719622fd461c83f7166e21f484d939b28ea343c929c4071a9542869b2841f0062319c0f783ed18722ec48508446a46b1de42b685b085ab0b541c451358d5a)) (q (ReplayFast.packedGroup 6 0x4f221dec3bd16214f269e493df843a3f629e4cbe717ba2b6c2a4807d1dc14bc633e87b11fc306cc2ca4f67840e3b1e3d886b90cfe19e433e820315e6316c03e835d18ce152c7ec904120e64ebc1298561279240121aed2a11d8e3ed40d9859506ba2bcc5e68321204d0d7691d821d1f8e3f841ae8f66a4772fbc3a090869feb4bc491d4fb588024af42264eb99f6a3ab476782531d713ed67fa826b04be3ed27facfc704aa3fd2763cec727b240541338fc6a7b309c41358fbc9d8f3ab476782651d8d4f5e09b851c8abf157c8c35207865a4a8201dc03b240d21b6803886d279d4f4e33c867f0f62401c9e7826504d6094c9d78ad927921f4481453c98d4201941268787241219f433c86b923723e1c93c93c920c521b613593ae86030194436832b06014f3e3e88fdca00f1f448224ad98fa2401a180c6a100ca09344368781064e07f456c8beb040e1fe418052a188064a829e3c149027a14729dcd05d0fa241629d7cee50fa23ba29d4c1c9274f237c31d539da7ea23b28c3c605230e19029cdc4070fb54e6630190a2a72f429c8c981e0a72b0d0492f53938ea24b02029c4e30c6e06fc3e38b9f01a637a437886eb0e2e014a9c4c5f515914e1e21e87eea70b1c5c3198536a4bb1bac92e53838de21d643f053758c7247929b9c3f703953ece7d9853aa6df104ca1153698c46517a9b2c5ff28354d7e40093e897b30fc45ec49fb882227ea66cc42319b149e609c9278a3570a348d54d8981f2524238ac715279d0f8e1f1802b0db20f441664885910a3622725c3f51c9538ee1fd8e3aa6b3108c2158c0ca6973b4c25b8ee2a68f0fec0e651c5834a47129a2c3cb07392f661fd8bd8a4030854900533f801e002c9df4fe582ea3f925d7c61d0c3e186c5d7532f8d0e121a568c61d0c3e2b42986c0df27053a2674a810d0212044474452ff8bba179c29e52fd8c5a16ca740c119022e3a02689c5d91a254bc600a800b01914bb63588668a5d30ee40f052e1a7ee4b6696c8e9b02263bca7d9d137094d145e28b8fb291f723ec88d437786ee1202928d2451da6494477152db8c9a129a96cc109021a3a2a964c5e10ba6164a960c40d0fc137ae21b8deaa57b0f541e58370a38347042a052b5803a003c0665277842649da955c6150fc14aa649d8313127d4a069409394a53f17742f3853697b30ffc5ec529ba2c2475a0bcc56b02f14a6625d9050a51717d44745289a4ca0ae428e5283858a4c62940d3d904e209d47104e3f9d6238fa93dc3f1039949169229057095e419a93bc217059149ce9228ed324a312b476d5245896a12ec825522b8be217bc64e51d7a0223afc1358fb8a17b1b640154fe58ade42f275ecebd04be3f928d7c1890b6545be33e8484995317cc2f78ca8a2c73e6482383871fe12d5e2fa85f10bde2d5a1bbc04b06ed3a1e7438ebb022e3b22766c3fb063e38ea75bc40d265a1f826edc5cf1bb53ac6a0a8eb704ba09cc7584eb7a82a3adc12c8ecca2c3458475a82511d514586133825b1f6143868b7820a9497120c008866886870dac52540b98172009a0bcc34302f143463429282a17b0d0c92250a1807e120a5b0c5f30bea17c45b04fc980d63f2284dc00d0016040a7f9c409235d2d9e2f985f50bde2d9a7f4d06120e212d476e4fc98c664af443684390fe93f16341847e9f671a0c9394f7588721e2c7934f6980ce3d5601e808a9e8721640f04f3b807a4e7a791c7c9068248aa755d2c3219d3a8e7558f3b1e46095c1378ea29e773aac13b82611d453c8e75382631f553aae7558f2304a609ac7514f239fe609547664eab9f8a3ecc12f8eaa9e3f06040ba80f69d831a1c3af43778812011402483769b9f089c33d8dce9c7f38fc7f18fe904ee3aba71fce3f1d82098475d4e3f84c6097c8094bbf868605d40af4b2580d201aca024ad7814e2c92569cad315ad2b8e85a934707d12b5e56b8bbf06422b8a569c32515a5376e2e985369b5f01a403081b49ac701f40904d359fce0dfc7ca438b88420e2a689c5e10a812b4e18c831f15a533de30d859c98d73d4c76581071e392b5e18d831315ad31a62e88732980f2dcc600d19306d52f9600b800b030d0b7621381b905b92b563a28ad497ab138c05f855321f12f0e33286530ec92e9e21f8c68973f183431991110fb2431c88f83cb0e2e43aa5c9c60d18d52e366dd8633171a1bac8884b8d81ca358c1e587f0967b06dc0b68b3d16e522560df889503d92e2e34086fc9707233497487690a392da62eb8cf700552a9e306911f0fb92a762a98efc911f05b416f8b72911744cc34f916281431cfc05042dda13e222c44981dd05ba0e22440c2411621090e12082031621090601882410c66090a1c9c33b2441090e1de8241111e10e4440843d082e509c1218cb118ce30e49cc8393191a0fb4223889f10fe4dcc173876b0e0a1fb2447c3bd153a2204120824321ae18cc87587f10e0a1dac4474a9d805a2a742078aa696c7068411f839e96b706841cf4aa784821f2401681bd216a0ef431990eb0fe24b9c3888717154e466a54ec3bd284e090c1208cb11762319c5fa841d0762389c44f90d718724e6454e4b1f8cf21a043da488fa83230e49cc8bb107263234633842705ce0cec447838a954f06f430a91a6951710cc93a4a31a2c23d4a485d0db1c7e19a244ac15907d120de2b088f08fd3) (q (ReplayFast.packedGroup 6 0x4396872803d1a89439632684a70a5a1a146a2845b07ca179c1e982131ed22bbc0a3809d059a009c7f2822aa10f399c831c2130cfe323a39cc7cd0f96116c97646e1920a1ce437050458c7600c281ac8570391323e3e687cb08b6323a803c043057204a609491589c871f342f383e70bba17547218e2d1feb116c89a4fe184c237827eec4fb08d53f463e687c70576521a7e7ce67096a35127dacd451c9212bc71a4f679c6a12dc72b4e298f5e1e8c7144f5587ca0f6c18383e10736390c6e68e0f1be23d547204f6397f6310418a8cb89eab0e0416c8c089e1b1f343e5821308b21a2c33440299cd600a472b4ed780ca3d52763c6872731367658a86df16092fe63d8916c95b32b6c18f8afe85bb10741f6833b088e0b7444f4a618d8600ec4e8c6a10d7d21b6206860725ad213e21987f08c8b138c6ce462187be0f641cc455f857223321aec2b92635075e34e9142808313ec01989d123b100de01b82228077010433e86790cfe1ae43d881d706ba213c01d8c9b075631fc3c087fb19a500ee3d8867f0cfa010435c867903ae0d7401d884f0abe4e447638fcf04d63b522afc0410f621ae433f86790cfa075c1ae803b109e298431093191696118c64f83750c8a21b43bf8cbd0ff232c42af923b15fd21b60b0876b195a3b5c2b28cf710da2372322c03b0f6219fc1ba80410d7219e433e81d706ba12bc7b346218ae618843c088070ff644546d986448c430eac2b98621100e36cc6464a618f621ae433f86790cfa01040eb835d0076213c56c93e50756320c3c08a6095b34f946524a618ff633f2488c31f088d21b641e90a680771ae401d804118a61ec433f86790cfa075c1ae884f075631343c087fb18e500ee3d886b90cfe19e433e804103ae0d7401d8a61193500ee3d886b90cfe19e433e804103ae0d7401d886d15b224441ad8fd895b319fc33c867d0f621ae402081d70fa20d72436c595210e06cc436484f8f6219e435c867f0cfa01040eb891106b900ee42787b10d7219fc33c867d0082075c1ae8bf9194a1d0448883a718f21e0465e8fdd210e1fe4129835910da32c456c8f830abe00ea76bcdb319612fe63d886790cfa010435c867f03ae29841ae484f8f621ae433f86790cfa01040eb835d109e3294530c3b11223401c820484f8e824ee42318c9f076241120ebd2dd1b962e4c4fd87db19661f6430381d7193e314c5eb8c9b194a118c10e8fcc83af213c5a98c5b19862f7466083b102da08740558f6303ae3c1a427c84f07620eac6338c4d0f0247e2427d0331f86213c10e8bef08c62f9a427cc5f08c63172335cbf918cd1916676846319f91886641846319010ef6427844686bb1ec435c86790cfa010465d8cd10cfe19ac350835d07620eac6388c9706ea4f941a08cfb274206cc65d8bfd063e475c19b93c719d6118c769826b1f990d7666890331f860d74765807d04ce12e458a9011029240e21aed041208a40cc65d8cd1077a2c541929011066e0d7467584631fc233ea1aec291006e13b4322890910d211bc2bc835c877b410481983bd010233ac2af8d0f100234743c08c97049a3fc411b90d718850ef627a84fb207204ec78e404180821ec433c939b0d723344350867f0cfa080c58a8ed714c21e1c3c08d0903fa34743108b77122233ec2ca93e5040e058463883bd07ee152c2fa93a70395244602087b10cf24e6c35086b90cfe19f41018ed714c207f45bb87811a3a1e1c684862119a22c5478685fb0a9618ec476883d26522dcc5fe8c7108062442530ccd1162a01f464b83a718e20dd49ab92bd1f6a4e449f281f5035a3b4c7548cfb17763a841298463031e3ad46758d09261e4c5c17c862d14c13c361038d0e9daf01043d8867927361ae4668867f04062c5403e90451f863b2c9c88c7106be0d760d98f72860305842ca4041840601049e9835d1dae1ec435c867f0cf219f4020886d2772118c9c88b0518ba0c04950820717ce0ef42b0821d0a963f52180c7b10cfe19e4020886d2722317480393cf04a608741808ad89daf1ec435c867f0cf219f4020835d10da3c3476b93910e82316a786c145240e2f7436f93d719813b5e3d886b90082081c1de93d30ac24f7c83b4ec78fa23b5c7e8826b20690d7602086790cfe1ec4436835d0406081c1de435d84060d725f2c5e10ba6163a1aec0410cf219fc35c87b127220d740fe92f118be2f9419392a097cb2d945848bef1fea087405287d11e190d7635c807703ea4bc46178b090636418a020c67d0cf219fc35c87b104060d741888041064e2f9403b81f525e2081c1de90630f6219e47639086a0c7330c6178b091752152c81ec42701be187c6fb4ec78f6219fc5f293910e823b1a5f2c7b10d7219fc33c867d04060d740208327080600ac3508eb921ca4c3c1258391085a0dc410381fd036a0ef45f2903d0c16163c83185e3057940f62b0903c8083081c02053e18c4e4ab29e4c5d90c81010602087b10cfe0dd435c86790cfa080c1ae833127920ef281ed3df1faa40f41358ee0a793435c9e453dfa7be2c0c2a28b04a7bf152c2a48cc0a7931fe458b8cd3247701f47b3c1b3275d347e3fc8cfc80831ec433f86790cfa080c1ae8f6700824f7c91d4041840e19f43d88595066219e433f86b90caa194c97883bd2792182c831858f008217642b5856723be347c75c53c98ac2) (ReplayFast.packedGroup 6 0x19a40099241004a008441280591c5a09c412f8df51ba22b748dc88b5240236446b6832909f6041c4a949619c2624d6352825f1ba11da684386e39cae1b8c6a282771c391c3e13b8e128dc7016409c8e48828f00f438285e70bba4e7c2a0412980b204a47278fd11bea051c72682731c25051e7e88df50d0a3f3c0a38d3b04b637442a79104828f37d401483e507b613444b088d11ba2481c7284129a0c6399c0948fd10eda131c0a38f6882530f941ed81290dc6370c131813912691b8e12e82751a5604e626381451ed104a686f882680b3016428c81291afe396c70386e31aa235c4021822f0ed20f4c1f08e1724d209dc1398d3f1bf204e43874d5180b2146471a81291afe396c2448fdd1cc6381c72f866f0052179c2ee82d1218a23f470b82610f5a375488d8d511cc1381e3808e068dc70a4471a8059025235fc72d866f0052397c85f8e610d9243946b884fb0dc60b42872c12900b235fc72d82b91c0f381c6fc50bf825201646bf8e5b0912179c2ee90be9fbb19bc01485e70bba1a247038df90e0222d472f8d7109f60b4445789071fba0a448dd8e61217f35446ea82611c2d3f76344822f007a385c13b8d3e9c0f09cc70b4d7f80b2122494f812900b212243e6869f0bce17743e4871f0a72064417f8dd51bf2096470b41299c6a016428c84890f9a179c3e585dd0f92084c70381290cfe1a7c3348fcf0e3e14e40c882ff1afe38146f082591c4935fe27a8a728253381c71a90bf09ea13dc02c85190912179c2ee88fb1cee35fc0948fdca17f016428c84890052134c6604fdd80b212242f385dd0a72016424481911fba010c8728dc304ea42fc69550e580860164244826304ba34bc85fc061024a2d427eecd6104ba3572094c043057204a429c4fb58f4a38826c3cd971b1609746c34e6f8bce17746a84e0b8e3e0bfc29c4e078912016494f4d9989f2042c2a647018f9a1f1c34282bb0e01364e6f882731c1d35460c88538998f1a7c94f4aad9cd611a470348fb8f9a1f1c88b47a3a27e4a7a391c12d0a711c3e0be80ce85a300cc7ee41338d12439202cc02900b204cc3918e1d1ce61eb413b826104e635146ec8dfd0d5e3f447c382d11cd639bc47d8d928d3742fc31d41338266399c34d866f1c691a6e38788fd218a00a471a8e1d1ce21a241b68da5006a11ac34d82731bf91a6e2f385dd0baa178c7e8869a8e1f1a540148e710d1243943cf86b48d3739ac45a8e0a80b304cc733870f1cde1e8c34d80290a62016445e8901155a1ad43368cc680b300a48f080591b25331e6cc8e3d00b219bc8c14aad80521f343e387c908d21a1437c90ed0a9e334c66887f9198d04be0978f3a926b35347e88d2e8e1f04cc387864d0e461dac3e487730fca1eec68d47738f3e1e848728e708edb389413b8d4c8e4704cc733470f8d361dac099848908a600a42ee85e31cce38d42d8866f0e1e1a143448e6b1ce21b2439187a10d6a23f447b87b915591c3e33780290f9a179c3e585dd0baa1f1c3e485e3042619a43b98e6b08d21be470384ed006611ac55f8a93218a1db438747738d9224d455f8a930eda1dcc90a41338266354470e82711bf904ce33f8fd1026644cc35e86a11cde43947358e731f6a39c2872c7cb0f8e0db4a1f875e82672b747e881330cfe1f343e582130d6e19a4009822f0572179c2ee85d50bc629cc7358e351c1713ec7034133805204cc8728e0b15ba1f242b0820719a61f1c87fccd10ff6326a705c67f11a200a41f283db14c244141838c1f0f92334c581831b0fca382a872c67f11a239ba099c13321c935466a881451aa2134479d90e49aa319fc87f8fcf1fa2153c697867f00520f941ed88d1220a35446959207860e0b6460f50ff9a8a19fc24485e70bba134494288d102763cec2a050e58bba122433f88d121fd04ee1f283d302753f3e3e687c70df13ed63f287c70f921f4468e4add8bce17547e8835d0a4100a60148add09523f3c9328fb48a33179c2ea851b08d214627e7d0e51f9e011c0c286daa1cb3f3c25486c300522b7470886e51f6938462ea85e31c213f3e872802915ba3f3c72650e580522b746a284b51c9104ee09d814705993d9e2af88b298b3098470e40298052019462c8f559c3a09846ec4c599cce00a40308add0952179c2ee867f18b100a601e84a901160514254803d01162b742f385d50bc63d5446686e51166499405f8ddf0a3e1b0c36c8e491cce12c40144f559c6a39242558e5695bb12a42f385d521ca4af49038f69262e3d5456e81470272147c4598f669eab12a487292bd240e00f40338f6908b60f942f383db04264c64577852b025e0c2c04e8827004e4c6c7f283a10aa622cc7aa531b87ca0f4c11582310d0a0b3298cc4a921ca4af490393171ece12a487292bd240e4c5c109868b0e72456298bcf6920c6084c71c868b11661ce46ee93171c0209647105317828e157a978d06304261a2c39c92ed9bba096c700455f8bce175469c855f0a3d4af695e906321ca38e4109868b25af1ce46ee825f1c414af6872827704c638d4109868b0e72372291dd1351ce51e9e3d38e0ea40f084c8728d370d161ce4695906323af3524699c2611a6543968729087096e12ec25491d71a894766695825d1a5d475e10987391ed2395c0a391599bfa450e12e8dd8a1cb421c25d846109523d9c87280671a89)))) (q (q (ReplayFast.packedGroup 6 0x117c0d685b282cb18cc0b2449589763b620b2c45b08be0592237c08909a90e5e2ab839688cf116c22f89b102ca27121f2c0a725250f860b090a6872f116c22e863501e214e2168c95f0062285213ac1a5216d09762bc846e849f1c9c127839721ae1e72117d02b0b363e520ddc4d10d85057e32686570df9051e3ae9394827319cc16841338b224afc2c94129899e468202cc6cd1b0a1be2017c6071999000e001802f1cad010667e8cfb0ff63292014c7830b61000e00186e500820db40148e1d02661d5c09c80590ab604a473387af199d04e602080030dca04cc3ab8e1d1e1a00a409c80598006387402c88b282731f1c3e4847102721e943d78e730d42399a09cccc919ae1fe466a4133800638749328059899a132c6a282771ccd0106001804100961a2c878404180061b941e983e124bd00be00180590082150c786802f02663d9c261929e8267150c8ac86b1253d00be02c802f00063c343559143045e34e46f682611b85016602080030266133c0178e771a72380402c85430d1611643e687cb1c4209643d18ddc8267000c3729265030a0f4c1f083730eae1b0c73341299c221b0a02cc00308c2130c98b404180b2000c34582130252010469d906304b904a602c802f00061a2c1098d391c9e389483187391fc239da02cc02f00063c3402c8d391a9a38943b6825f1cee1a946f040598912150c3e6800308b21f2c34587a3005e000c7868129026601647028e0108d21a7c6b081bb1c1101660018f0d025204cc09c869f00b104e6017825b1bc2379423481bb1ab904ce2448543198e3522094c6b302664762017c54300063c3434585e70bba084c0948139028e00bc6a48d2f04ba14dc355815e84bb34bc6a4873902bf0974695402f8006233436c83e507a604e41668543005e09d40018f0d0dca012c22c85e70bba0f842f182130a721c6c03081250126040c87a8f1f0336057a017c003119a1b641f283d302720b340178275800623342618f69017e22ca0a3c0030a86051c78641398a86000c7868139028f418c66341398006150c7b385e70bba04e40a3872309b5051e2a185dd0baa190400186e50a86157c36a81470eae1ef20a3c0030a86157c09c8f0d005e1a9c0a38d0d04e72c4c0b9c54919d1051e7148fb51cf904e600185431ece04a434582130e72130c8eb8d2a825301dc020c54300063c34094813925e2051c26d80408273000c2a18f6702523c3434582130272418c0a3c69f005d04e603b92d709b504a603b854300063c3435980410932136a020c0031ece4a02017c543253d000e0948543008200bc4138073027201048318003026701dc940402f80060104831802f25da098c13a8dc280b3096c6ee402f82e601048318003025200a402c8e39005e19cc27a846b115e23042a6804120c6000c09485430a32043c08a8d97200e35ea02cc00304c609dc6e4404180b20104726870f0005010600180591c5a00bc09485430a3200a4109867f028e393c33984f508d622bc4838133052246ec0208e5082670164001867f0f9a1f2c10992410026258433440038252150c28c80590426000c33f90631c5a051c72784f5253e01063e687cb0d3e29cc33440038252150c02c80031a7600f4020813302862d42099c1290a86179c2ee8828808301647268df5008204a42a1929f0252150c737404184ba3742001c1290a8614640018041026623ec6a64133828e04cc70282731c4904ce09981471cfe019c48a822f98b237820b9ce6b028f04a42a1851911f504ce09485430a32084c0998e3d0d0a1c0439c81731be104ce3488129005219bc09986b511fa431484c85e70bba17542f18aac82671e7c099845b0f9a179c1f385dd0baa084c7358e710d0a1e8491d40418006116c09485430a3200a43e683e50f960f6c1098e771c72352423486850e0235ec39c86691c0213dc6ee86a9022e39ec18382d9183a022457240038006351473380411c82051c6e682611c1d051e7c38d928273245417b92fe8083084c7aa87390d1239c41098f550e721a242f185d50b1e04a427a85430a32336c2bc81b31b49000e09480290006352469b80411a5e04e46909099115e23046cc8d251a6634ac17b8826827304a438285430a32401c97f404180060c4494040038252116c2a1851900520f842f18213007a019c733866d000604e427a8041045e051c6bb422f86221c141f283db0616209c61382db1b0d04e618880670e0a116c1f283db07c2178c09c81470616209c0b9c25d1b99051e0928093229e009c0b9813b8362057a09cc3110db20f941e982cd092a35a2001ce3502721a2473385e30baa163c09484f508a21a4433686c90a86146401487c71ce2000c2338a6919be22ac862880f11fa1cdc914400389ea1144348866d0d9200a470e87ad223623f486286e1000647da09cce67007a04a422d85430a3200a43e687cb042619a41178139057237c427a8499198104e601e822f052219b409480590052084c09c8e431ad21e9c27c911b11fe46ea09cc03d045e0a442ee845b042617543e685e707ce44d4348866d025200a427a91bb1212241443488fd213248a43b98d808253016472b81290db21b8c3b4813b1c9a04e46a4413b8cfe418c69d84d1250a234409d81471ca11da63718e5700b21da472680591c2624d402c8e130252084c3e587cd0cfe) (q (ReplayFast.packedGroup 6 0x194c48587a715361a4400d80790656150c010846e865707f43d38a9b0d22006c4dd842706560e5c0f1885f1076265c03c845d1cb229cc18d80a708b50b66216925a804b10cc0124267a11a402c16c9030802701e420192190026196c2178285267909961328fbd1f8e09c4756426584ca3b3c133901484cb4f641328ec288bb117c00d868a88b7259c1cb811e80f31e9c54d845b03fa080c03c85430f4e2a6c00d896713be2afc4cb861d014a11723d0c91704d309a43d0825328951a463d38a9b08b7116c00992ea8a3306e43e0842b28c9116e55987fd157d116621987ee80f3080c00984590a32116c0fe80791061146633086530dfa1e9c009845b12da2a6c28c869092db376c98349418f4e2a6a484cfab1f6e096c75347a19fc6095c809476d8b7e226a2afc40124311536190821d1e0914be09881270009146600d845f9572200c559445d932e0fec2fa83b88043008422d845d08b223c429c851b0c5202fc2af43b9a74e0732195c61d0c3e2712012c4070899008622e84590c26031c28d40138f4e2a6c01280130042006c55f402188b21e8422d84d30cb6194c35e40138f4e2a6c22f801b05a207f44cb832b020a1e842a780210026032c22f8a730a621c740538ef303ea0ee2233c82103c5117e55f8025865604143d38a9b0a9a198432d87e30c3a1ff4400871f0d22299c52c8ab30f8e101c6a58a8316d2117c2a1852f0a9e14648578a73004a265a22fc7a7153617bc2178691080e1534533810508b6116422f84d503624bf470f81fd152626ec2af8997089a119c237863a86571e9c54d86610cb61db43f188010e3e1a444b38a59080e10bc195844c8edb1e843b6855712cd1db63d38a9b0cb6194c22d845909a62afc00d86bc8abf117422c86910c22396403c851a88df259c2a48a7287731e842ab83978eda259a168ca5910122aca0b2c4010899006e2a6816505a224245498a67132e2ae430d85f5077229641f8801b1282184453983970c7623b441e8da703e6259a1cbca730a920e5c4b3401b82ca2a4c48489970bea186c2a68a6708b611644dd855f0c76150c237801a8abf0ee452c82d11572157c5418909132e059454988eb11da427c41e836b212a2dcc51b81890c32286a1dcc16515260b4455c855f150624244cb85f50c361f8c22181f507722dcc101883d0036463a4b0d3a716e5242616889091571257e0c7942a92b312d47684957918e23ba4a9c411218d25060df8940929710fc186485990b218ea2dec4270b7925160018f8c92831f24a17493d843a0c7c7db493996e624d6959857e9267228471349098c661462483c1e1120b464c5b948ff88660c3247ec203011523ee30a813f1183104c0ec48b588024b3226bc08909ad22be308947290fb231c28048698ea21c0620683728c330d0421c94528aef0cec1d48771166d15d63b783af046e3fe228cc7c7037a185485744f18682113e216839885a3113c52c81f5137613c40b282d10c662f3c4278a3715261dac76244f18f9e1e9c34842d1889e1e9c16885f30ff20ee652c8a1b157e1004219816503ea07f42268a93077226ec4cb820312ce119c00d863a89231d5c8c6401b88b6006c22e80210a8618cc86b913888cf23ac476909f107a4df499489ff064e277a168ca5104060b42227c7a70cc2196c3298665100e4d3a1dcc6190c3a187c30d8466805b10e4a0140258c2a18343088a590bda1e9c22d801308b20084065802514fa255c053863b1e523cac47588ed213e20f40e48da7006a0ee41fb8933089e07d44d781e103c601740a780d70921009652c85ed0f4e00b401280a70156257c4b6893d0c7623b441e88eb11b6427c2e7845b08be07d449c8b73128a13c44a5842326d207848d7895889e324e42eb85d50cb6006c2168341215625049388427274a0e62012c0130c22008430a80cb0c1a17b401284591e5213c479985791df6061c9ce85ed0f4e15d2278c51908b2004c30880210c2a032c7948d75036e18342f687a717861f5479884f1113623ac2bad0450c76257a28cc45900261844010861501963ca42f687a70aca15dc77d851927522a3228cc5cf0a3100b6009861100421854065860d004a116401688691e5215dc2ba8efb0e023cca016c02d10d3029c4b3402d8c2a1e9c434802d12bd21a62f6863b08b2004c30880210c2a032c7948d75036e17b447588ed113620f42788f310faa3ccc2bc81c890533ccc2bc9364904b181c8ea47a7904a18a422d801b08ba00843d085550a721e9c86b81f702051e9e3d085550c52190430387a715712096314854d08b6117422c85590a7204ac26a8a66901f181c6db47a7957e1fec1038a588f47155426947a18a9a299a3b9c7670f791db64dd80df13fd09a61348251200508be117901e8ed3189c2d947398c4e190239bc1b11f411c8e2cd8f008e1f09647ff454d8952194c32d845b0e1e153435f90668a9b116c38784592096004c00d854d0952022c25b814520c11c3e254865b0ca61afc009801b0a9a12a40458459028a1c3c82884ad20e11c3e25884ab20ad1536254865b0ca6116c22c854d0d7e4912380c751030d1b8e52c8801157d1b8631785ea8abf1d3c2af454d8952196c329845b08b21532348c6610cb6194c332934f0d172afc3fc8ab88cdb061c9df455f88b2117c43e454da4e61afc771451988b6) (ReplayFast.packedGroup 6 0x165c523884d213e2912523ca47074a25fc5b98a2a948f26045b98a48948b08542cb8207082e19540088d9914660e944c08a5d149218940b681e106fe36cc2aa90f11ed6291c2318a448b2f06942cb4d99840e448c6cbcccd074a29526cac74f21451c863038b930e9e16543de85930e424f226c9c21504263a8a6c8c62f2045361e0de87c7082642d26c2c32113b530ee1d28c3a8daf174c36b4d81935e440a6bfc78f19a935f61d292549af71d749234d759d2a3a247408e9902263bc26b8c1c10386009c29793349adb0c2c4b683049ad3005400580ca9ac318b424b8a629abb124445993e49aa31efc2fc88989a9331e44038805191a3254666c0bb168631e46a48c8b172a081457c8d5126fa33326a8c85b107a4f146d98c809a9318ac3bf884f18f202ec5a18de9172a0fc4186843d1812105c66a820515f2037c05d8b431b6634bc64081891b4e464c0ee4d4594662c944858d4519290a36146925c87c3154c8f840bb817635445ca40bb83fa31e40ff8c8d017628cc6a48c970c2a104c0ec817f190620044048e6d25ba326464a86810e86435c66f8633114a302464583e10fd935260fe8c7903fe201c64640bb83fe32340fe8c79017604fe4038c96817707fc646809f1aa22e540fe8c7901762be430f8801193204fc5e890d718123524986413f83fa31e40ff8c8d101232544008c9903aa28cc6dd8b24817707f463c81ff191a02ec05e8807192e049c09f88011cda4b7464c86810f2e1bf26a8c1ff191a07f463c8a331002201c64c936f192d35260fe8c7903fe323442d887726261b6440392dd192d35161d98c4c9a77037c0c481dc9a7319ec8674d378d221fc2699c78f0f1219a2697c6290b6e16d429585d10c8134ae30f930c9a4b029415593289a43125c97e4cdf8efe1d0c4528cd499af159431d91e70afd117e142807906520c14859845f058d1c36271870c99ab18bc3f64ccda1ae30225c5c61525ba39b45928b8a9993181c663c55523a9013e30386270c822e4c3a7939925464ab4024804e998324d40e54939881a1f72491c62b0c0e1fc434890ea8ae717ec49143e18ae60f8464645738f621cd43b586230aca17bc2b9937d15f224e464b8807040631e249cc7350ea2313449181fb1685248e0b689388ae717bc2b2885b10ba427c46a881f11d615ec2ce863b08c212242a184ab09a631fa1f0c6230ae60f844368c4d040a2be4660930c8ae71c9c311859905a628cc353879d0ae61d3445245738c521c146048c970e4e081c63c820515f24c342b9885b0c8220f4304892316862dcc62645738a860fcc213831d01be4c346fb885f213e220c44f82e704be111a1f0c3e1040e31e21f0c6230836325c3b5942b031215cc1f08c598ff632621f0c1ff1686106c39389230c5619042a1820515f20c7406f930d1bee216c03b883d07c206d22b9c599192e15cc3938735189a1d9c3268c590f39330642d883d16e607fc5a14c599916034c5ca86230bf2159486b92eb0c66302463c8807191a36cc62c8c810c8215542ac8c7f15f2118c986857b11ae217262cc41b1916188c3048b4302da4e5c5b9884d213e08149be920e92471814640860916861cd451985d30b9e1d544cb8c5921d60f5c36b86d91246029c1028af898b328cc452c7170e2219a22f3d2e505cd17761c1837f1fd90bf67cb83811f1d04a634f866305fa195448980111066085c00c8219114a04a41f487c90bba179c70541298d3e1954489801110660064452866305fa44cc33382191f0e04a41e990f708062acc19a871d05fe246c47881b3036216449f691690f3a1edc2088766983b09044ad48a5914a48f25e1c63322410bf617e833508661c7a5cfc0870106009a5c6c7dd0b9e175c3f890b5132d2d4648d917e814710343a880a2964b10446df89fb218e1bb433446918d4e431c366869095c71e047154add8d3e439a56ac6cd0d5219a2061c4750186146a55fc5650c36167a55cc61f1e8618ea3cbc63309d21c4429e45178f363c8c3cb4053808a145c24386870fc1004e00980529497004c5254ab380263fca556c0131d6d2a9e00993b09543004c78f4a9b80262b8a549c013154d2a360098b8c9507004c5cf4a7d80262b520cdc013033529ce0098f4094d3004c86640e580260392533c0132905296600993ca85df004c1774a5180262a8251bc0131e9d286e0098dac942b004c9f749ff802651824efc01327b927160098dc69377004c8ef40f7802603da07ac01301e91a4e00986929363004c9ea49af8026487a4cbc0131b2925b60098de292cf004c6be49418026451248bc01321b9242e009932c9147004c967483180264ae2417c01322911e9e009913e8dc7004c88f450580261412348c013221d19a60098668804f004c013468b8c5e1dfc3f64665807e1202330c3290115196e91088a08ca717542f1921c89f704fc06744f9802610d41428341215642a40e183e3105e009c59288a288df10cca4642a980761afa05cc21d055102c600980b10171117e00986851bc511763938f2688b7004c7ba82ee872f0e5c22d8f2d09ea3ca222dc4f909f641421cbd0731e6213dc82c432b8aae1372168c0d52681006e46b88c880272504009801b0dc501e614283290615006e009801b05a1008631587ec8027080c4b381f500f200841938012804327fc32d86610cca))) (q (ReplayFast.packedGroup 6 0x6bc75741878ede0ebc80d4163853a199c219842d0cba1e64068842f042a058c189857513c1058e10a821314021dbc1d78ff904a23f2a068c29d085a28ca017c29d085a28cc06887cf005e0a74217842d0866198c32e86550cce1c7c0b187990ec22aec4fe821504ce1dbc557416381a20a742198abb061e198c32e86550cce1fe49a740d1853a10c4068842f134626844d2842d02c6269a068c29d085e10b421980d1144627a45208a0902c708541098313046e08747d440d1853a10bc00c801f0862080c08181b9085a105c0c38293040e07f420280d102c60f044b487fd12b5058e19d87c110b648840b142938372080c0c3829d085e006400f8431020610b400881fd0192101414989cd128e0f4c4bf44058022007c06489cb128625f41e9c31701be50d2149c2030f8206e414e841706760a4c42d83c112de24ec929840512a90a4e14e842d082e23f4910925307a5061e14e842f003e1f0421684170022008c10989c7140a27b44f7893f07ea0cec484925303fa27dc0c3897b0192388c052816d052524262178a010ffa081c4fc48fd947a27941c98a1e81a328e43fe8a2e805f0a74217842d086610c420b80d1005e27945618a1f137a28f4502827f0f820fd40dc833b102e216c1e0820312dd00be017829d085e10b421984170f7e23f40dc8909144627a45208a0907f209fc19d881710b634ac101897292131fe401748fd805e0a7421984310ff22702017c0d1005e0c3c14e842f085a10cc218841713b22aa44d98a2f13f2284c551827f06760fe40dc87c11126213447e81fd131523f68be820312b50346017830f0e6a0a74217842d086610c420b83cb24a61f74736861101a227645548a2f13f2284c4c58b2b14f629b43e0833b04fe0fd4227c855252d034639a802f1cda004400f829d07961f7430880d10046494c0c3842f085a10cc218841707a6113c5118a411382282453c899d15120fd419d81b904fe4a5c055816d109a355c449444f804600440c3861d089e26944f68a11224e2972227c7c107ea113c4d589ad134e268c4bb9297067609fca22444f87ea1f040dc844f131227dc5158a6b04fe3092227c1b907ea1f04109844f13de28a44bf827f252e02ac0b6884d253a3bd2227c1b907ea1f04109833b080a25ec4fa8b7302da02ac149c84d1dea0a4c77b4405867606e41fa87c104fe4884449885b109a0f045b98203126d0f4e14e842f086610c44f489cb1342271c4eb897916e6213484f83c1040624ea0b1c9e10ffa2762017ca47053a2abc39a802f08660f2c0b187dd0c1a1ff4511873f1511058e39a8a130e7e058c53d429d853a0f4c226429f9492276a14ec011042e006410c801f053a101c6c383e90056001436c911301a10a764ed829d1212113c10a82130f42101436c829f11fa133c268851d14932ad436f8a6e91fb004400c88fc9213085c00c821907d206f4002829f8022007c09b80c8853b113c52489db080a004400f829f053a080c064429f842a084c151829f166d0a7610a8213199a0a7448482591e05333610a82131e1e3a1412a8f049493085c10c83e904062922525c21504264a6a227c02b216a292c2008a5d199a080c109893b036208742278947074e3f0a666c213042a198c32a86fb1d712cde752890904be3ea252ec2031285292e6c286630caa1bec10a82131f7a3fac12990149493004400c801f037a03240024a47942e2abc39e8ab4929b253455a4a458646276a516c5a92381289632e8655042a084c3d08fb71fc61afc12a80891d750c3e103830f156a285c10281f7136e29544a687bf15c6435c4b18ccd13fa07fc19d83a512a2264c79c8189031e29fc6c88a8e93e7258c06f89fc93531dd459b49858832106c4f7444f842a0864227498186763ce24a8c31d05b9253e29585b6929b1fec55d430f83fe0c3a422c97901522612390c5630af9137e2ad8640861f081430381f7061e285c331865d0caa0044011866709be24dc6d98cc712a2292c4a78399030e25540b684631ee11426008801f0192396442244df942e07dc18782050022008c00f8db30196264c1cc818714de029c77c816d14fd0e6633186551a962e4c20886fc8687081c52a430f942e0c3c10383b113510c3e50b830f15c6081c6cb430f840e0d0c1028a170f8e00440118213003e137c18792c71cb210443a780cb216a061c52a83a5149214241cc80a713250e6610a8219145229e41cc818905e114266aa83591ab10c3e26f8207042a085c284894d0c4a10ac5168981139e28941fb80a50e42213484f892505e246641e0838301aa0c3c4f94a2d874a28ca390c011148e071c0b08720929b29741d28a408cc30e9c1d88a248a13085410c83990362364c303865d0caa331c35f44df840e08540088219129a25cc1d2841d0c4a251c1cc8189035a07843908a488687285c01180110796352c0c3860723aa081410383cb1a96199c0118a450ae2181c86386d907b21f1c33186550022085c00c8213003e150c31e85eb09be142406585550dfa0b1c5248d9910a6215c4638da5035606d43308343074a28b44a3937d13dd0d0e1a18a249b4b2b8c4c98a7f0bf636944b98a79014e140a6d2c1b90f8218942e68565151d36665238ae3086a264c5b98a8912aa0f044fb4a4990b620f453f8b731325291630383cb1a9608543138641040e) (q (ReplayFast.packedGroup 6 0x1284014460f8c1e082a4f7c40701c927b6032803d0d1225124f4c14f00aa20324e2c3472615148e03989c4825b0184096852293cb1dec1a4839c93c3176c2ec9125278643624ecc5fb02da15fa2b4c5690c89275e01d838493a7183443848a388264aaa438c67b0cf21f6222fc2cb0dca147211fc435050a0c1411f87c70822117c45181c110e1117e20887c7086a0a141f190fb08bd272e31789ca939f1e1c0ae49cd886a0f741a48d6c8193176c06440c38c26030a1e9c42307a5097601a825c849f1abc1274495896e12524e5c1a51e7d271e0018d46938b000c9124511881a14420f5c41103d51ce630187389383180c66349bd8c1a36524dbc403205926ce30192a2828f10340a349ad8c224e0a01bc677006d26ae33d8bf8934f000c92149a581762d0a1c6c67f0719268e377921293430fec59e435787ea0d5a1a9c3fb06a5229e3e391a6910b229c442499d884247d2147c1c1051d262e21a8a6686ef3f141bb498985764a224bfc6791b9d04061f6810092fb10e4539497b87fe2aaa4bcc0a926b925de21c89c492e70224195428d8c5e44241468d3292df138c2a9913692d318bc69987f092b718bc4aac407086623024a6c3490e6524fe2b38d209213062469048c19a6e4472422c3170edd1f5e9f288cd09210e6e10c821507351e661a3819722d11aee10b82190f9210cc1f446498f8e465a2eec94d14a9144610c821325dd09a65b99097142e058449f4267883a46b41b541eb842e084c46041e988220b3a068c3a51c75007e13481050f8e007c20880d1216a2da435d41d3814e1dba068c10501a2112448481fd0a1103464aa801f082209a408282671cb20344219843d183a1e640e9809f14aa26dc4fe81d5863a1dba0e9c01f082204140688433087a085c109817f866a0b1a068c01f0822099c13481050f8e361c85a8b69041503262f085330b61007e0828011003e03440648d8702fe1124017417f81a205fc1348241020a004400f896f019105fe0828011003e03440648d8702fe10f44aa417f908a0414008801f01a20334331865d0caa0854109817f21b6074c319871f0f421afc2a7853b1066256c69641d3820a436c008801f019a138c064821504264b7428885390f4220cc525417f820a004400f80d1019a138c0648d87037a07540e987c70cc6197413381eb03d21c7c2f586490a22444a068c269020a1f1c32e8655042a084c2ee861112d21aec068863509c617ac120817f276e146c2a789730fae25dc199897892ef008c3338e1f275a06b42ca857092e7099c14e417f8bba18440688635020a09a44b486bb0f8e138c2f58655002205fc2868c4b21e105fe2ee8611020a09a44b486bb01a247c44b987dd079618d43e384e30bd6197432a82150032008c333821302fe2abc4bb8571224a129c3b191eb176e25e635f87a092ef138c331865d0caa00441868d4f275a121438f8d9e92e7184431a87c709c617ac32a8011042e008c33382190fae16241f48571090a07a46b0417f84d20904404896914a90346134810512d2082c0c3817d02fe06b40d984131b0e177430886550cce1f743b2824101a225cc4bb829d087202ea4bbc215042606bc3d88fba92e70414134824112df361c199843d053925a63e38407121211245b490b492b727cc4db45dd8f8e198c32a85dd12b6101c22490b50bae1bf4983495592aa0a7614e8a5492b71774082833692ab09a40828c1c928f187c893494387ee369a330c661141e0eac50645dd805e211452581b31286061c2ee4943842a084c7828f0f04a63c5249fc2190426472a422c3250642273a1a1c49716a109a60ff8269068517762ee884484d30c3c47e90d703ee0414221830f0cba195410a821304d2396419989378d7a1e82134c105088609a486d830f13260fc447e8509126e181c3e386630cba085c10c8aaf136e29bc4f993c5014e354c777883d0666228420884470fba0fa41d684391a8924ee9e893c4861f21b41874937842e084c188890901a210441634909842e084c20382c7005d23f655d87ff155d230637b82ce8f331524537476f9a56037c410476187e217fc0e54293a60a1902132c29304ca0c3c4a686270432084c3bf830d0fda0f2ca268d2e8bbb029405389d284cb09941494269883a106c0fb89a284cb25343158993156a07dc3b790eb08860c3c00c92e70f9208540088213003e1d841e88409040a032486b8db302060ccc2ee864111e2099402b883304d1099633186550df6084c4ed8d751b3a09923b7c30f0c564b9c1e58761842608641b78161214e213484f8a33136e0dac54745dd8a4e0c3c0118667042618fc9f281708aeb15942b94431836e227c4508893107a0a5c9a34405862a111a133c1bf04cd0f4e0c7942c870f0c5471d42fd883638ea14ec80115750a4e55a8805155d099e3e4843f216909464048aae830f185446041639a6a4042068ca55148a258a017c02f053a10bc1018d85255100be14e802f02c60f2c10c821306e20dbc0d680d1042a06bc3d887a082c70344017829d085e10b421983cb0cba199c10c82130f32058c4f48a090626513410a81ae82c7199c14e8433085a19743cc80d1005e10bc1e5821904260dbc0b18186835f06bc12882fd1f2509461c385dd1fc506be80d85dd1f2d061e10a8213030e280411b8fa91fda3f8c1c1826b1f1e) (ReplayFast.packedGroup 6 0x2a442e985d108a6125c6cf88f10b6606940d884651db640dc12f8ffc8b3f02240da44bf92d6188c0dc820503fe081c2cf883d097e17b441986010bfa260c4c3855b0ff636dc4cf48338bda25c44cd8a5b278a17ec1f88a77150e156c4f08640897f20f4228845708a6115444c87bf077e391c71989711336073425f84c31caa04546a1459f840e0814311845708a6216c46e836b0b3e16740c4876b106628fc4a48a27261a27c48da87fb148520ce42d88330bda331a419cae3040e07fc10281b908ae11544198ac512e2266c52d87c123324c342e68a0710ae1554927927b1442042c1d8903890672b8c0ff82050372115c22a87bf0b9a215c3dd8833036a058485389830ff6267a419c08708a2114c2678833209525ae31181b908ae114c22a898515821efc4c98a3b135e216c46e859f0b3a06243b589970b9a215c10281ff12d6266498680fb214e37045018a7502c2027c927855b16f628745b98a84932f265c56049af95821efc0dc895b132f18040ff89989327188c4c5c45708a6063c2cf88e110c60daa4c2c457130a1dc4211818f1bfd26164c28a3f040e20145134985930a1fdc3ff8992930b188c0dc845708a611544c2898b0f7e226446e859d0ed6081c4028e2b14bd262e4c28ac50c46115c229820503fe081c4b8899b14b6262c2ce876b1c55262e20e81b908a2114c46e88e1107a256c431927b1c8e38cc0f1810b020e12fc2618edc930b26144c58ac49327081c52d498b8c5617b40ff899b0bfe137c53b49858c0220144c1c1ff040e260a4bec4390cc525de200914092d310343a8917a92c70d04934820124b507b607a81ec8e030d04380495b88aa115c44c490f8aa2243a4aac6070fc12506303850d218e1f641e5840d0d0e455493f450d8a1a3f1249bc61d0c3e2eaa460c433080e1844460492399a635fc66249178dca1d5c93249138516027212ac9131d9609547e1491384a6097c754490b8c5215448f442a18d9a0a820ddc6a1122600ec0dd48fd8d021b3c0114011802227ba11fc011047d230600888c0919700444aa48a78022256a452c01112d10a36008828c906300446c0482d80222e7a37dc01115a91b8e00888a48d770044699469180221a42336c011164919a60088b8a8ccf004466f46638022248a27cc01109f102c600880b088b7004422d40138022004a330c011191d19760088aac8cab004455045dd80222a4a288c011151914260088a828a0b004453e447180223fd20cdc01103350e6e008897c8733004453440e580220392187c01113150bbe0088a58857f0044177429f8022294214ec011146d09a60088a1a84cf004450a4265802227fa128c01112ed086600889ba81ef004407b40f5802203d210bc0111361085600889ae8427004445342098022265a100c011128107a6008882c8293004448b41438022242a09ec011106104a600888ca805f0044371402780221412011c0110cd1007e0088026803346a43ee401180220524288802e802305240a1813d0252110c3308011005e007c0118a2512c500460a1813d005e007c0118011042e006410c831f063227f44b189db087a35c432441498046197432a8215042624da0a1c02f14aa050c0fe82030a1100be0a48023005e100c93b86d900561aec10382be829328141344129887204a20a1c023042e084c8e3802e827b110c47e8143061e1772094c781073503461f68266804704a4331865501a2008c37c86fb065a36cc134402382521f1c011813d029208140a141498892112c85a41438cc6197432a8667053904f685e80d0804707a4068813d0a2604a409881430f8e195400880190046199c3198149090a35842b88db30a1606fc0de8201179e51cc33641498c6604a40988149027a1d8c3e381e90cba006423884a70e72353c1ec830d0403080c128413d81a207a409486630caa004437e8483090e0e6419689c104a103461008129027a03441f085d70c2209a415f844b0d75034610081e90caa004424380d10c1a0822068c20101a20826104826881a34c1c068420183d204a432a80110ab2454409e91f1141e120a0f5c3b11d9907a60f5812904024f1c06884490896282498340d1825204f40f4831104ca03420f4c217042607a2068d2dd04a2372c52a82510cc6197432a866714de034486b829d853a4d3a068c9fd152e106c14e8bcf13b6264c50b80d11465094652a8251144509961028128840307ac09493c7041209a4100826514a90826094844b065a082414f82bf1cd21aea15fca0d144509a6331865d0caa199c50841eb8252052409482050252284c19682c103d60afc1948a550caa198c37c81290622288c404829d155e2f3c1cc8985146629fc1d58a290c2a264c1f8858b04d128a63ee94730e6a285c6be81fb1325288e32a86630cba199c9a741eb8cc6197432a866721da07ac508ca11269d284e094813d0cc6195450986fc943f02ac9bd8dd29427198c32a8efd0c221bea507c9c1090d27e60b085928253283c0948207183904a609489f91419283e50781298252284c4fc8a05940a2952509c12913f23074508cab5100e2952094c2150426112422586bb0bbe43ac6938b9102522f02507c9f90bb9283655a87f9157528262ea85d7216928160ff82649403427c69549f9803e258a4fbc43b0c91233646680470b2927d62b3862d13e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23120cec409037e0d040ce84371bd64e8c32a89628bcf2c3c4f085e70f5209022f3ccff03ea179c4624459846e0b9c4ce87050ed611624f1d1932651179e9758705179e2c3c1208c3519162eb411b80df0bce34aa4f0c8cd195527760ce8618938750e407d49bf937e02a40538b28937f2f8c0528b5893731f2c87d401b803627a240ac01b1029002600d8008901b006c406464b8036192a47bc01b11ed206600d88189023006c40849b18ff6342a4d7c8051a0d262e08b8d008abf157c27883111b0517e62fc874123f91c86271922d0bd6118439049758c0a156c6db4971a3324a1c08e4821904246624b2c4191809252618e841b04fe44ec71348cd900e32b2465c32728fd145e97b85169193152467048c58ff2342a452c12305b6047240bcd2b01be109c13f885f1106503417447a99006341a369c7f91a111a6e36c8a1e85ab216c42e8817111a0b5227ec4110cc512fe4fd82698c6609a216fcdd302da0cec10e83a705bd09a63f8877704d1115e6dd866c845708ac94888cc88ab15b401144538cfa1b8a228ccd51afe23f21e2c6910df616c20fcc62f07960f4487593371149055e31785670c1a1f1c3ec90c70eb20f2c1e888a50da643aa093c68708fd006e0ab89ff08a225d400d88c50866049c4f08de90ed61c444528a9114e207e44b2861b0a921a6a093c9b9118a10cc228801b024e0efe38888a4824f2a444628433024e1dac93a412793fe187c4c588c50036049c2fa81b708ae114c34d84bf19ee0f141df88dd11c220f443181cd03c6042c12882031291114646292eb02af2af40ab89ff0ffa2ac200dc64f0c9a23140ab8975080e17742288a8500364e6c0a18a0d1439006e32789750c9a231420385dd02ae11445428971024e1bcc34286f10d02278c53a80ab003605840b683751439114632789750c9a231420385dd12e2049c4ff85f508a2115c22a87fd157a232c54089b127361b6433c868309fa26bc46488d70af61ea44da90529363193c4ba864d118a101c2ee8a810286283450c497593fe25d44018ab692eb055c5584971918a27fc4ee88cb918a055c4ff8ab114e2200c55b84070c221bc486348c582ae27c44ff45cd8c1a00bc3ec41579196055c46285cd158a1efc09389ff0bea06dc22b8455040625d44b889eb22fa26c44264971824e27fc2fa81b708ae11540fa89b71386280c50545cd918a27fc4658157024e115c22a87f92666173442d8857040625c499489e703ea26dc4df8d2b140d26c64d8889a918b232c4628857157a173609389ff0bea06dc22b84550f8218742e648c582ae494c54088cb118a2af24d8c61f136123160938b7302ae27fc2fa81b708a2115c22a87c10c3a226c4628a191b9651cc36c861114e213f44eec549040625920abc8cb13ba27fc0ab8a5e942f199c63486e2942b10cc3198bc304d2275c3f8469b824e27fc2fa845708a61a6c67b48cb942a277452b88ff1522285c3b588cb03ea26e2465c9ff0c36115c22988ca942f27745458a56942b2f3c51a4a138692468a4eec9ff1002277455e4a058f061eda4eec9dd140a1dfc50989951431284e4ee89ff100e20045068a1293bb27fc4038ab7142a27fc400812708ae114c5488a81157a186c5068a1928e6372c4b48611146a29c44c589b91bd2034c3b586cd19ee082446e89fb107a374c4ee4a0d93fe049c5b9816d10a2235c5064a1593fe200455e8a051a961d3c1e683cb221a345c4eb826894272af418683cb156e352c5404a118f061de40114a0f813e1b641f049fd8aa646fa4cac7510f6d263630687dd0fb20f3437886eb042a20c48a582be9307138c8e1495d8ada4d4a47ec7c921d608b41e582130bd6239636790c681430cec1d480a08e1b1bcc3f0447989d21bb447240f788f211ec37180f704ce1c34911455d8c16260a1f2c49709c6153c69140c38c2615740de84e30c5a358406185eb01d203b42b7801e824f0f94093895d131923ee2a79256824f049c4ca48cb831e0dac195d1190b49049e09381fd02af200452b4127957a27f45078127156d04de0d68186824f014c30a8633119627c2066c4a325f9014e31986150f8e06f42888e6d25ba36ec33680530e861d3447e86e30cce17ac3f685710f620074007801702ae061c06688fb024e04dc1958fb2941f27f4507931f156d283e0fe89f0941b114422b85ef0af9257612081fb12b9282630a89da940b2adc1f288071531280e30f921b1a5518c621f863093ff0f9454c49fd83fa201c52b49f194ae202455840f781ee19124b8c9710ff225d207bc56b01ed27be30688ca93c318dc46049db8c66232a029c4130c2a014c0c380491ace121c34188a29377019c96d85b88037114422b8455003512fe22b8453097d006e2fb84ff003615f21f2c20707ca295a4d8c1f51385260e271923f0ace070c0e0895b0346128c956495b8292007c23d859087cb0f946d98a70897f256c93743e5897e29940ff89951306151c1f249af88a2114c82787a920990e1e1d68386933f11fc7e2899b8d0e1f624ccc3d907a2198a4cbc43d0cc5264e30386408ae71cfc2b944bf897e07dc4dc498786823d1a4c2c83d01f50f962288455278a17fc1f2423f865208fa25fccc9097d260e102896492d718943f3475f8ebe1ca48bf48338efe45fa26fc60509bd16ce3c985b6897f12fc2aa86290c82) (ReplayFast.packedGroup 6 0x67ea08830d0d160f549d086e2816702ec0cf88a32246290c0598c53197232945a580a118f102ce53287c90c5a06f420786151cda17ac995821319aa14cc05985ba948732e44018cba833f067c05d922b148a290c39d8b9d14bd290e0cf80bb148a103c5248b9d1502185452192dd0cda1b642508a83013e2a146528c9f12ae326a542ca4315092a0665e87f9197529260cf80bb2456291439dd0d70c632e6c53e861f10b1067e05d8a451492228c06986310a6a067c39d8a6525f91cee06986310a621c0c39d9076949302ec52281ef2456292430e8a5f98a62d2c9d38a5e9493252c65e48a3997a1ff465c40bb9012200440380bb151e05fc546862d28222a1c545417f900e2004404817f1a32346c4518e6d25ba35fc376814282ff201c4008a812822102440390d726860c343458c431776292437181d5013e05fa547ca8f1a32346c6b28a7e951f18b4a08894b151734744f9d47314ee17444f94a81a686347205dc8071002202454080bb15162a36674817317722dd468d80a721ae07546204a8b96ae2a1c6398cfd177a33b45bc8b730c3e15249d34a87a1ae1dfc186868b07aa2a1c50bc9fb142e115a543cb77188633ac5dd831d03a502ee540880110122a1c6378bb91a360fb420e912321ae02ec5258c41074a2a269528d2a950f103c5408807100219a467e8bbd19da347430f85490c2a290c96e866d0db21284541809f12ae334c542c0b3225d2a0e0ec81ad0b6d19a689190d71b760c3434580bb082e1c443348c4318e22eec18e8d2b07da46b2540c807100220240f793ad1502448c4a58a7f192a33e46378d1916ea1bcc6be84111b892a066398cfd19da2de462283ed16e61524053831d0836214c41e883b1142047c22380d5074a380c64c4a7f81a637a43c486e294fb30546958b9a94f718346bd4a798a96326a09bc62d28221dfc66a87f107ae0f542048dbb0dc628ec113817f026e427253bc9e91b9529d601d87bc86ef11fc343837694e73da43d04a718d763352537c31d16711a3611387550d721a32536c54916b929ae5908d2b16711976308865c91cb0afc146421391ca084a534c5f30bea2d3a533c5f50bde2d1a062c0c50a39299620885d10ada1f7451390c693ef0a144fb4a5f92864dcc0b68c9c947f2bc451f445f818a117a52ec03f124d28fe51f8b0a94b328ec062852d0a6a14744d1847d004528be31685b10ba248d43f68a2f14b1296e0e0946e94b3138c29b8e0d0dc5295e1e582c68e1b10443a6870c93030e944c041d183a206d2517c52b0a62295c05aca2f016a007a52bc0c50e2e1dfc31692350b621b8c51d847d276d295626d84d50cfa121a229c28905990af624b8d9f27b6114c26d425b9d923fbc12d900e826f1f2415e843d066902ce0d18199016604da451c615081e0a7438b88a313d21a444ae4a51863a2e12525c31d188129262a48a47900e33aa39dc73b18aa32fc3a08ca68e7745dc62b873b189d29162a48c9e948718543c1866c948317449264a3f96321d0457a4a3d86820e8a51dc6f50dde008a517ca2f003d25663a890b08a3f146c6d8851e82ff0f5c113817e892b3b7c24a8959209128ae38f8059145520be417809c94731adc35c8022946f12843c185b683db10ec0f64a358ada16d2519c77913d128be4178b9694570a241674a299a264bf2511c1a5249d03060d18a22816702cc0604a278de61d92512c49723890e2e1d7838a88df4aec987846e9447066400f4a21962a200c5894a1d9776200c5dc4a1b977a1fe45dd4a19962e1fe458a49b18636074a40cc437069a101c8168b0f143210dc72c8a1b1362206250dc1f5069928660fe834c941b276c5034a0b886609a2503cd070ffa342a083cf13020e3d12501cb931a2e1bac10049af84021eda1a6c9af1b660d324d7ccad069a10dc5878ce10c0e331c662854703fe2dac05393c510a620ec4d7932493ff10446a540538826352c02949f193f608224abc5f108c618ec4ab8500869b2c3c1a682408183030400f434d869a279a110c21f0442192a4cec61502fa1d449c99283030d0d3621b8b0f069a435c4ce8cad10122dac61a8d0707e227c45f9932904fe20f46928bcf11421b646458b411b960e9463249f19cb227ec40c89eb887e09a2004c14f00110d3621b8615161e32b44048d0713d627c41a649eb9cda1d4463283ed03de2eb420e899d186a34ac84f889f0762111a1a6c43d082606f43e3934313d639b496e87430e9a057c15f869322f235e41a692b5030d27ae2098e6d196603943a189ea93e327ec3368dbf13d70afc3be93868013064c1bc80088eef1ddc15f49e98de61bb401149e7995a20046854819986a2dac67081d31759179e65688091a0d10de6848437040e20642f349af864a32b22f3cb0f133a179a21bccff161e179c4d7843713c330d418b8bf2935f26bc4db8b0f0bce26c618d8c34935f233467f499d986a0c7465645e78bce34223d4c3f70399074e2a481d28bcf179c10387a8930b1edc53087bc8f531ea440cd0d71031259606a8df292c7261442d47a98f5220664d88cac8f5320642f38b0f195a26bc5b58db315c6322c3d483f319c236f407d48c58e6a160240cc1ff0bcf179c1208b0e8f53106c4b245e7900e179a07bc5950f9218dc322856b0ad210fc07b45e78bce2c3c21b82408c9720643254437a1ae)) (q (ReplayFast.packedGroup 6 0x1c8446988d9213e215c0e48a6a84b7096c75e8271150912463dd84db0f06020c51d8e9080b318b424b923504d61ae451c91ed09d2423c9ed853900b2020c748426b84d61ef2247c02f080601a490c88ff27d6123c55187b70cf61afc51b81b104f601f4524448f88060db690c93eb11fe2a2c17ad011204a09847f3427b99a21fe46694279a852426c95842478fb628cc3db406980d2396401784030c7218b41238561092e48d44f9802f00d218e472c82470ac218b420186d70f761a442eb844902b109ae269836d09b5091e034802f025b18b42018449179604b40eb81590d6e175c33641d795462a62096c62d13f61f1c36b87bb0f7a1a4450887510bae0a243978159001e005c0cc881d1255048650881078a0a1eda07ec7bb15021ef2034c0fd00d2159c51792331546348408384cb035a1652083c02f11fe297c07e8a8f00d2159c517923315464d8c24b803b142213a43c393eb13ea18b42018d9f0a72016484d914f14561b6c248812d02423b749d7854919d501a654780fd0c5a00bc1488599124612a424b86b90d6e48d401182470d8e041c276854f1ac228ec22e80692466095415c81211dd24ebc76d8ee51d6a19c4373805f091e44c448141218242097c7ff81151e25048681c81151e3901a66b08a2f00d217448d8410781fa248c35c862d092e48d435b802309d21f343598a8f005e0c4452f88ff080618e430b8a91020e01dc26884cf1b3e14e402c80d52136453c17a8a2b0bd6086c5e581d7246616ac090827b04f20e5c1358823036615e2411cfa506fe32022bcc5791efe1f44675426ba77233aa090c86f10e6427c41181210a921cec6958ba283af041c49181b1225d04e63fc8cea820f00bc47f80fd12461ae43168497246a1adc01184e90512091c25484030b322a4c265825505760ae49a4853118d6041c7458ed31db63b9475a81d70271041e12f810684ab0954541826b04be3ec212ac2551fe1248e54780fd0c5a166431c8aa30f6e28bc54c867b0ba2178c2f2856111a21afc51b86a5145a426c4208069090a4edc15d8aa912461fe46684aa980fa2a0a551c78305512a663db8a2f0cf6178435f84a10d3e348a22ec4cf00c2456c28e4247a7d643043c3842d05b2117207ec0fd092e18b412387bd0f761e0c28284e90f9a4ab43c393eb036213645ed8588848f03f424b87bb0f0e4fac3c19091151e091c1f2854f1ac228ec26d806122b6459c2e8825783623482123c4970f761e0c84887bd0c5a297c31c861704ae000c15d82af05721a2436a802309b213a49a48a5b048e4be44164257955a095a3b9c26d1f6116465558fd686db00fc99740fd805e1eec3c393eb0f061ef431688ff080618e43b985670eae14143e682890aba15849ef8a9705760ae4459836d08924d242c885d701f91dce01787bb0f0e4fac5478a990ee6210484887bb0f0628ec551878727d62aa4556d20b04da2aae1299002955342443dd878314762a8c3c393eb04af3fc47e18257207d2a8e15782b91ed2499401e93b7172e2a8606092fc953300bc3dd878727d62a3c31c856127be1dcc42081b127da3da454bcfd5152e09b41299000952f40ec12b8fee8ee71ef42018ea317b6000c157868908921dcc1b4c36907d1056624b923502b227ce35b866d13d217443ed87b1145d05664fd87bb0f7a1e1c3c18a110ea24e8c4f981591a412a4e6cf93db00b2121c36a8045059d2a4668f8cfa951f07d401746d793f61eec8488783142227a433682890dad2a3632692368b7346742db40c58c5a157441a876322ca461403385b90df60314045481d838220720ebd18903ad216630f88591a551dce84887729493292475f4a8b86362a266218a878ff23112542c2591d652a0e12a8eb495031a245084a7f942e0b3415086f894f34cdc38f4a2f8f6e1eec33d8a2e94bf07f40174a499d6a09647654069a2b601a425185b6948728443dd4a2f8c5a1eec2d8917f09421afa22ec78708b9285e1668685058d11763db87bb0cf61d9c32c845d218227921e4d12b079103f6515916501fa1c7a229d1850e3e28ec22947318bc61cc41f449f38ada1cc49d180228e771524613472f94221cbc9d1467fa78a029c06a8be88cd30fe41fb8b4e8c6317d44b044e5883a0c74544402f805e1394307caff0a67202458944e5805e02cc57f8801162e05ee18683d50d161dfc50b40b395fe201c58a402f805e396405981379486031e40488071a3102ee54080b59002201c68e40b3805e39640598a810f92252c3bf830d0d160f2c1ec80b50176353c5b38a790e7502ee3bf93151296358424b912f00d2036c8ad8a2e816b138c31680c70c260d8c5418a5b02f6128c29a80b4816700bc72c8801100e3474891894b262a0c3464b8bbb18860f6420b831d1a5604dc84f8c71113e0fb47fb402f8166159c05d84e51146290c31784110c1a055c3ee86ed0de61d2401783c51afd139605d80b30ace18e44ff8a810c5e252c98a877f061a1a2c2d883d507960f5c1ec86a909ca14cc011860f266d14ce3a987b30cf219fc19a82c8817702cc4048801100e02ec68d8d19082218340ab87dd0dda00bc0bfc7171afd02ee4038801016627fc68e894b017605fc54340bb929619a454340b38176291491580b30a66228c52190d71aca29fc3184533816602ec31694110a6627cc54045338166) (q (ReplayFast.packedGroup 6 0xfec69244f9881213e2385c5f50c751a5e34b870a802718340094343901233a2030d3bd00c21a9c1a1472b883610745c247218db24daa387c40d02861f72373ca1f16f11b362f885ef19b5199e3a686668d7b155c9de46898ba6367a338c809188116f63ef8c528abb10343ad87da8a2b050c3ed444f87f606dc19d844e892b155c6cf44498be220e441d88c311de0efe28185c50c7508ce476932311dd089e60a831717ad0726a0887550045069e72983231789011e11980470086061a0acc62d0e1e4a9a096d1650df501665ec81cc805f00bc201902d00b103f60d6893e805700ac39083e280b304b402c846f00b200bc09681a701f904b601788ff00b203f4317822681fb016407e86e70a2a11ba07ec3bf00b211bc31683bf00b200bc2018a1916d204b424b8159246a0f5c22481c90cae1adc07e41c98392091a096c059077e286472c802f0c7212542b0812c877f00bc219862f21d60efc3f887890d4e23fc02c8403144239644f48d6514ca1f6c343868924661f8424b93711a4114565e593ea893b109c57644958c724f7c2b08670891f00fc243446f962e1ff458942298f9a523a113c9ef1441069e9298a1880c3125c91e8060818b22cc71b82c880c3125c31693bd034e246c53c4059805e26dc062848f00b2018472c8257063611bc113802f07ca153c0c881f504520bd2247c05900c211bc1f2854f08e7125c28a446f805e0314247822700b2100c3619219260638fa062c0611ac200bc23781f500ee089c0308e5900b2095c50e831b0c3e037c2de8d8b0a860312237c22700c2396402c802f0806095c36181f5243228749f580df1a610316201844d08660312113c227005e018472c805907ca35842a7849703ea145411484d308e60efc158c4950561117664b8803192908a6906845c844f00bc18880611cb201640fa822704f6287412b854b00fa40f2113c02f0c5a016436180610f9210cc89190eb08de1574113848f0a622624751422780b200bc0308e5903ea287412b80df0c3e448c23786c30622089c03b85bd1462152c66742278c5a1f242ae843321d60efc89184e308062f6c75182af0572089c4c48229013a1cc44da8aa0892b1ff44018d1c80c300bc0fe81f500c24bec02c84950ffa2de45de8ced1362311224acbb908cb310418d882e86d321649ac8ab884af095c62042b19a321fe468d42758f8e100c15d82af04ea4c1c3ed83e90452089439542758f8e0aec15783690e59063624e86bc81b703046904061831a016401784030a6214d406d81f5213609d4247806115ee456c7488a17241a134c24381b1127d09d602c818d0a6a14c428a802f031a036c201921908ca14c49ef825a832b1b3434f871e81b7063429a853100b200bc20181f52136036c0ca848f00c22bdc8ad8275226648346dc42758c5a134c1589165230a121c2b3893f04ea16c2158c62d08661fc41df81fd10de0ac20cac18d005e07d484d81910a6a14c402c84030a2a4f7c361819522ca120c24a8a9717b609ec224800305760abc118836986d21f6a0cac02f00b2063429885350a2a07d484d81910622100c1df81fd1082359439687e0831b00bc201818d089a10cc0ca8059111506560178403031a48649f58195031a01648c290b7103a20dc2959366906f06c49f6949914e520760c693eb1c7d0656017818d03291d963fe8c44877f10cc1df45ab88462ae2167c42d1371095e4018c42831b00bc0fa831100b2100c40e91652266297c0c682b9058235a448a8841218e174475182570fc1063652f802f103a46148b281f5031a0c4402c84030c724be416782bb1082431c3ed85d10c1a1d947f28225003e03042518d21106d0b3e02c802f103a45948999185031a100c167896d1d461f840d885ab1a412076316802f03ea0634188805908661fc438886bb03fa2074790886f10810ac618882b090df448c21987c90806229c6b285d722ad2076017840310de08a4113872d103921be0178403059e1bcc40ec059062200bc158c1f510810636144818d055e0ac440e4841943a20bc4018b771886074c675482f99d231040e98b74903b016440e87e11a4216ac12a47e18c7215849ef87e0904733e44018cfa903b06c412a418da7d6448c0c647e18d862a5a397c02b00fe1c8636c88ce8e1f1f1c306923e8dcf209c9f585b3834a16ca370c7c90dc11b5e2f885ef19b91b1e33c8bb2893b127435085b68ce3408438790388b57020c04385e10ade20bc41645798c5e324a28ac4db09aa19f4899449f83223f22248cf51201e0434764448f83ea21020b9c54902e61ff46764453924e48443f042798c5a15720ebc62d19261e4c4a74075893e01d20d3c49711e101a60d389c480b300bc201902d005e100c034844d07ae016472c86390c5a09e40eb84970d6e48d453b89e91e6d075e2b081d684f300bc02c8069080611341eb87bb0f7a42443c181c98ea227a454f40fd81fa1e8202cc02f080601a422683db07ae0f5452f81f50c5a123c24b80590ace27d42ae84a522fe275c090827914fe0a8445492a080b3123c017840300d2486447f93eb00b207242688a8b06db3afc808825f1fcd0726017840300d20db202cc02f080601a42478a5f16ce18b424b9235089a0f6c1ec83d703ea23fc02c83e51ac2124435b8a3b08a63a4422e809f1b5e4f6c0b085151522) (ReplayFast.packedGroup 6 0x3b405891f11c1a1bac5c58a70852f221c41e81cb038e0d841b285c105460a5c1ab41358c5e18443e384e30aa646fc3b18a5b0f2e128c0588e0d0dc61aec2b681350dc10e6e66c8349a5ca45d2147c63301e624120b8c3d1079a10e430884e30c66154c29c8797104e0e8c10a8471133648b2061c8a1107a227c43f909f0c66154c8df8797018630b45ab827f0c464e9431984e3087218443e3828f0d22030c3fa83df069205c2061c6110d22030a10ac6eb0de208521ccc7dd218e1a0412840c3935a0e6c40d40738aa618cc27184390c221f1c8df85390d220a3c1cf839d00e60d240588398817b18b405e81bd09c6154c061851e8733154c706839893531bc432e49058e3a27f2434c44309da05ea3b0c6910fe1011e209861525be011a32dc31517e9085e34d8dca82f7338c0bd87e3042e21ba1a9cc3917ea319c32d8c8c842f085c65842478dda26ba10bc1fb03e605ec3f1841f06a62ec45b6945b10d227fc6788217191a0eac5db8c670ea2091c67f836b1352216c19c883d0ec1091e2088246842f0ca411f821701aa319c482919890d32fd476681eb0756319c646834101451d864348760831b06343614353883e07cc0fd835308222ec45b68c3907e20c643ff8d0d13f627fc6788b3718ce1d446e586ed135e32345a1889f213e0dac1238cfe935f1d444d74b3787e22cda1a9c7e306a6516a5dbc9ff19e210446038d7d19fe1cd41234353883e1f045fa8b6d187209fc18a8a1f06a61b645db4a058102007a123ca05048d2ede6e58c6697671dac0c4942a9757155c9574b9f8a12352c63b83cb23a24e2a54ac1750302007a542d09f279927c66e587510dda27c43db486982c221a22e3c567150905ee0bd8cb0870f2f3c439417b83f605ec1c38b6d10de07cc0fd92d1176230e468785c7191a2a5467f817f10e60c343bf868b07aa0f6438880c9020e33c430b86e10ada1b8c4c093a118cd041e3bf8106952b0fc4399c36b213e227c5a144bf87e20e94223889f1142427c41e84be8b8f2f3c91c44bf96e633d42e38d90870f32c454a8b6d187e2fd450f8c3882f732c425f873316c20e1c0bd8d10972350443a88a0514ed05ee316817b02fe240c6788d0d191a02846338d6517161fb45c6c7890d7627a48884b8b8e220a743718b7b8d762572481c41102ae1bb42ee4287850e4b521c3cb61097e1ccc68881f32676435c3ea83868b8f06240f085c705b91f56186877f0d16199c1e587b323a21f6a399d1231a2112fe5bd81fb03e62db45c58b8d1a22115e4fd84111b7612fc22b83d50e66444448187da8e67174437689e90faa27c43994b8d99fe07cc6868bb1191a0f4c2bb8cf10fbe319a5c5ccff17ea2ec45ac8c8c870f2fd46868c8d070e30e25bdcb7b179e34425bdccb116c233fc0f98b7b0822343468882510c9a193c6b285dd18ce15cc6784b7ba8b6435c1288d0d17ea1cac61c8315143e38ec36c83b30aba319a5b0c1fb16d92d666008dd28ae715942b94b5799de2dcc6314225844a007a331c40d0cc52d461908b4fa6f202e25a3c32526c124b6496836a9687106c18c9360926702e41d8887712652cf619d89a8966f2dcc1d8858a965302aca288dd28cb7106c1d2833b0cb610121a9c5ff01560d4c71d4b25862a0342591c4e90bd52c662aa93da961714942d64af78e361ac457ac52d06112bc63bf8d2f15a92b963bf8ad5031234ba56ac77f0041291e5238c9e958b1cec57247f588721fd48b983a287371d243ac839a9587200464f4ac1979e322a55ecc091577287c5e8440587de106c202491598de1ff4639430186022de2466d0d7180518664668cae805b45e401689150c312ade5ba880316ed2ad686b825695631dd4a154aaf96f21fe45bb46d38da6342a556c3132769236681a88d8925b2184496842495570c7458a4aa988121f243a88dcb13f61bb45c64aa38262363240dc81b07351c0614580ea89f31d4438043e798be494c6374217842e0f9c27c43438686327a550cb0526422f9a54fc7fd19d12a665248afe952f435c5094a9390de252c4394a8f969620245ba4a8b97ae20245fd4a858c1a4ce40ab4a8393ea1412540c56d234529fe19080b893e727cc5de4a7997fe29ce4008bd694d743a45ff4a6597fe1ff45fd4a5fa3264c82524c801162d28ce3f28fda81d710d48a040e781ce03ac00f4a31973620045de4a2f87e60fc45914a2d977220245cd4a2b98f2202464a4a138c72228c9af88091a3527ce3fe8bb886031ff45ba41cf839e118418049ef8a922b9a4e2c8df0e1526ee6e98545274d1d963b28c4093732fbc0508bd0927f1b6449f49b5900633a2155cdd301560aaa4bbc3ff272e37040b0809f06e63a74166496d97fa200c5fd4951836e2154990494f8a8a18c2495c92b16c124fe39a939a9257494c5ab49238aae526248ac6ab2181240e3a18022919f151466948ad9592374c56d48a98a922c5a229c04908a5229e2b38a648fc300d48e742278c361f820d3c227020a069a096d1850259222e55186c2910b10b44bb45698f9615a2439c137233521be05d91148cd30fb43344819805e2062420c4c3137520e63bd8a12825f134409746758f6234e2291c8ad0a45097633a825c8e5f041439748378c5a28b2218c3fb086120be1d2895085bb0e9416e481d87de22123f0c5ef19ad1cc63148df28e5b)))) (q (q (ReplayFast.packedGroup 6 0x34c6f4829d0185058e5698333035210fc4ee88e703de1f5c0b187511bd229d4134416393ba0d345a580b317b2299c30d839d03ce058c63c439d8c7243849708f4d1d7e027c08783b8835300bc0fa8ad3066606a4473839d18f110963aa86e284e709cc439416983e605a20cec0bb0c2214820b4c0b502d207d4451416983ea02d465e865b0bea1874212802f033a0d3405d87df1b96256457f8c79194a1b645618a450eea029c31d844911d623b449288db107a05a2212c65b15a602ec5398dcb0bbe2bfa0b4c425225a4d940b488a48cb707d4325c1ef1695190e308947308dd18de3088e5928e6299222dc31708b518d62a5863a8bbf09fc2b4c6d90e59105620484148a4351cc05d451f862a2cb20d4c43f1c0615e43c981a9032228f2063c3ef062a4ed205ac1f3018e02d433840c7816a031c25fc80918dd031e05a80c70a650e7611b8fe684e710345d340c7818e103405a84430a3e20641ce87df03de202436b861b08860d0c13984bf16e9147e06380b5101207bc18e840d0886284c5458b7501a6116c14e8ce6873b2e9c50940c7816a031a16dc89d0c7502d605a839d0a3e2bcc16d8a488a3f0e7428f80b484cf06b4133451f8a3e200422b8c728a3f20644ce895905b6147c4008b788a3f20042fa861b19da152425fd3a727890e761ce8ae7073a02d457981ef1592103456d8a49174e372c34d8b04873b02d41ce8c0303de2ce422185f5097e0d3430d8bc5265220f447694730c221cec31d44bf929611f64008c44873b02d423e839d016a11f4400831d0836110c25f834d179a31cc13f932908b64fc40698de9109a20f436c8c4d0e0a1c5c388876b10fe236c45085cd05ca101462f837f225912fe4a58c7288fb07bc3a8880128e6372c308847d08e22de223ed4730c22372c36c88010ea20c7422d8bff08e3190c069445b84fe1cb220fc807188510563ab84a5272a1ef43db834518d902d605a83df900e31c21cec1ef167d02d605a833f9bd210fc134833d8eaa29d216dc43f1551038631287c1084e09fc1fa8dd3109a427c492889305e2466419c833f067a06241ce876b0fce1c2438382db01c10d96305895a86c7107459b40bd848602f216ecbd50ad228ea0f8c4e30c1643e48af8efc82f7065c91840ef867608dc1b5818f291502f66588c6700e621cc4378311017a2a8c6f493f103121dac0808c8c817b03bc039887310de05ec18881f117ee2ed41948c3d017a2f3c64840bd80e610743e480d11a0612fc5b883630c2602f20f8c0ef00e60ec4439886f06222fd41948bcf176210741f684471142221c61c87bf00e621cc4378d4906760b74068818919fe3644678897b16c103be039886f0f920a44197843d07be18dc07780d31bd207c4179836487bf1054039886f10e60a44197931502f62ec41ef92e722f2173c2ed82f905e60bfc3c0879916c6116c0588521172e11f400f441580e621bc4398291065e4c54039887310de2ec41ef878122f22c7c85d43df99fe0c440688c8c86fb01cc4374365882a22521a9c06b0a750d46007800b03550d1e9a58edc852f012424142639dca41f41319004852b1a9c011421f99620c6461c421b8bae177c3b0822c838f155c03041718c5a03042dd407380e605c40bdc20302f505c605f86f70c220f82071c34702ee4ada070c27f07ea0aac59491990dba087c07180e10c9501ce03982031961051e2fd834121860dc40b087351981030e38887db25861bf2039c14702e232340398d1110d2338c3088bf503f62db406181b9083e1f041f783a506762cf467f87ff1a1a244444f88a1112620f45b98cf1137a05840e38295052d05c6039886919c618441b2886919c601cc6888bf518ce0ec40fd8b6d083e0fbc3ff8d0d06c233c45b9883d11422442039c07310d20a3c67140f187be263437586f10e920afc418407390d2338c308807302e234443e0821b176207c45b681b701e20d4a10dc1711a221f04039886919c618440dc836506a505c64348ce317ea30e432d8073191a051c13f841b07de144468683ad080a227c84f8a8506d6035409a8cfe80e701cc0a3c1f3176101ce5fa8c3904fe196c20d83ef10d2338c30881b900e634443e081fb16da051c223943106ca0d846338cf116e62134429889310f60d441be414797ea196c4348ce303f62db413f83ef0c22228441e887706fa086c0b8840d028e430c2388cf082e32fd41f7865b04fe21dc335837c81870d94633407397ea30e413f865b07de21a4671861103f62db4061840d028e33c42fd8073109a21d40e581612186431c10d851e80e7030c4c38cff0c460d04206886919c610e45fa8c3904fe196c20d909f00e62dba061c86919c630e432d8bf50a22343420d83ef18ce030c1d98446818721a46718bf51872196c0fd8b6d18ce448c67f8623087209fc20d889f1142427c9d9883d03c203545b9818902e2030a039c1e101aa062403940f1a19203c431a8553237e04b43b1465d88f6146a1bec37d141e0a922e0c2090f69147e36c837c88e3058437443dfa35626342e687590e3220c21d1ccb31a961d3c5c983cd07964434375820900461fbc34f87b286cb51cca1843619966280a1abc6110dd6424c3ec846111890a3614686eb0de2239435d874b12b90a3630892c1235619743ad871905190a8e31786110f8e138c2a9813514b6) (q (ReplayFast.packedGroup 6 0x10fc07b875304d103de0df860b05ae15ac21f80f708f6099a273c60b0bd6139c1b2470795be15245f5447b830611ec2ca4701867610844a846e986422b3228fc51f167103ae1a092d3227a0c3c9a8935501d51b9e3da91d10fd91b860e0856b05ad1b469a1820a8cbf51cc2eb85cf115e372c3a887c70f6e1ef401d91d1223a057c37e865f0da222143ce42bf857e2d9a36bc9e326f90cfe19f86d68dbb32bc0c78c7a8daf494c10542bf83fa32a20e4c40d0f8e197427c418ba8221dfc8f787190e260afc0e4818b0f711a6e3c38a228ce318b4043882d092e08646c48a63019d0dc61b880030cb919ae8e4824d0d4a136a32ec34125a62a5432dc1c30e0117662ec85cf0b25097612e88b10fc11956667880319a1192e29583088c8747246af45e78c9a193c4d4456989c623ea1f2cd6105fe0f920f3c1e70e1503ae1a080eb00060dc22abc4b320cd14fe7758ea10b363b6a291d05f0b363e6a28bc329050a10246d1447d88fa325a28ac60b09c603b407480b10cba007a23ec7f919310b5e3e486330a7d0b46382892c8287050c168820310310b46016809502860aac5d682d117e6251c16b42d182860aac23e82d119c111f6101843685af080c58742d1915e184450642ab8286145c016847d0aae0aac10185231432251c53542ab84060aac27681fd0be2179c2b489951b9651cc3c185d322e20b444d88ada85a3109c30f84ed0c72374c42682d105ad0aae0fe84330c5e009410187f1062200bc3c785e703a62b6c13f83fb0a2a1b6415545e79592251c5964557840600ba23ec143005a02542ab847d1439155e0fe855713e6080c6e58b91159e1b64590845b16f9155e0fe84330c5e009410187f1159e0c44017878f16fa09fc590872d0db2145228bc517028600b41018556827304e467645df953e33b22b4c46f14ca037c0b9831711d1155e2ab802f03fa15a4426909f1a562c122b4cb5d0bea2a822abc02f0c3e07f42ab856914324c34535885b107a4ca45574569880218dc32188af222609fc18b85690601158618b91748aaf18bc460852391fe00bc213861f144225b497d930d01be09fc18b8a4e8a2f050c04a85170a4514f60428a048a2f145c5d14523974627cc31788c11439145e457847d91fe286a189c27f06264b8a14cc54b10b1050e016809502860a644f38cad100e34244578dcb2686338436c8b6b143e27c45f94299a82211f428b8523084e50443e3840d0ea251cc6e58b91053236d473687bd0bae17b436c815f088229e433c802304fe1b441f483390a7a20043738cec8a7b06e464f8cbd169602ac3e083fb10aa0732291ca310a4614ca29cc68b28221092299cb9b100e2eea23ec47d0175148e3a88db48a2f50440ce847d8d1610962128db48773154c1dc42bd817e0a1c271855312de4c74691801f09422962151c8330aae178415e4143805a02542f3863910e6284c516851708fa20240fd8b7505460d0c0bf85150db2287c5458d650dda27a40a18b7a8a2b1034888851488fb109c509863910e61f7c65285ef03f62d2c151834302fe148c6e9847d1515148e30f884d107a427c47681e303c218ec06a81890a8a248c64d42a38c7221cc1518a128a2f18e4105802f151628b4509863910e6185496e85230a2e14ca291c63910e64b7430a802f1516284c57f8517928e0d0c375817f0e1d11f66b28b8b171a335223bc0bf059511262b3862d092e155c04484d508ee036c27580e90a710ee624b80891ac2135407680e908910b662fa85ef16c90a763168553261109ce5cd831516f900b66018273012a0a7401682d886d31dd44af42d9950e0b6423e85f506d22e14101881908562a246e589fb15ce1bb41dc8ab9135e063c604436988fa17d416c8b89188e372c45789fb17221bb46158203186e26bc4548aed181a063c1b4447d95124d0c59c447593de2b121dcc73b115e310a16cc203170a0b645448dcb28e61d44457815f0b9e174c8b88ae70c720ee406a853d0ac213143de43b98bea31145e28a5f23310b660fe8b38805b0a741398095086607f410182d908ea2e1459c8819005a302430d8423031e4e5c0b083b888eb09cc16c89f118850ee69c6826885b30a7410184330662059214ec29d100e305214ec27305b20ee414e444988ea007a15ec08905790ee64f8847d18290b66139809505b22e1414e8dcb0db210343a887dd0c22305423e8bc51672309c4b48db51ba62af46008c34873b15144ab42998ea210341a091c50f0e165c14c83710a461ee219fc40b1a950b661399343053b107c60c4273812a02d45c2825704e61d9462084330406100410d80250fbe1f1c6178c3507a630241a0829d05b21e443c583311aca2aca14ec1ad04ca22d2139c1fd0c3e29ec1398765167218bc10188c1005e309c4f7863b11da20f46e98bc484e717d42f78b34816b19c460a4095812a02d40fa8c1483cf237c9944095812a02d40fa8c528353152462e4169814e02945e4416398e61fe463840c3862e2f3204ac1f303ea030c05a8169012a1f7c31c833f10e5025657f81a9069a058c3cf861b081210fc0df86390c9621cc13980d31bd20d0c5228ca50e2e0a74053870b0a2e1f6c47686d9012a20f446188290a01058e19f8cb8818707d431c8169016a058c06183411bd61954439840d24d20942061c6390352058c09b840d04e6) (ReplayFast.packedGroup 6 0x2e60fd83df097e02ec11f89ff0e9e29e40f98a3101720d841ab880119320c7c0684357817618342fa8cbd18f210ac1b5818f0eea216c6ff883d0ac627e49b940b987be08fc05d89ff03e628c453c81fb097e02e4400841d0d8102e61ef8059047e02ec4ff8b931a960f2c1e781f314621b6453c81fb097e186c65e8c9f0856374c055884d10a6427c43d80f306d6078463c81891a2e27944eb8d6d062202e211fc1fb07be12fc1fb834f0176016430d81f314620d5c400841d19fa07c45b98c99109a20f484f88a103c6035411f84e7122229e21abc0bb197a32942158c0706ae31e225fcb7910022d2a1efd0d700b10ef625f8c5287470f7c629413f827e31e21c4cca5100e33ea02cc20300b109ce64a87fd1931091e5be8b951752087419d83a70e1d0916637880318e1085e3a0857481c32ce459f89a501de2c8202cc05903f618e40708801042e19146228b790836091467e81f3146207c464c827323f206746e5838919da1b6450f824714f109ce2b285f5036e200430d834f16e605b4426885310a220f443d88d711da15f431d84610a8609cc3088e591dfa48b43908a7884e733b42df889b09ce386a0f8c5650c721914603818f23f207c46ff424583f620045bc86390c8a1f7c4ff8b9323f229e436c8315143e33b41b08c9901a207cc518421781c2202402c81fb042e31045ba81f308362ee41228c95087218cc12887f107121dac637827319f214240d186d90de22fec50f834284e717d430d856516e605b44268851107a427c46d88d711da078c2ce857d0c76035424484610956150c4788ccf10e2135a122c0e11012085c0f98bb903f62dd41f887331881085e070805903f607cc3198511179e115c5cf80c78e560e8c1c78217018e09146e587510db209cc373876b2856063c55d8c8084e72fbc50f8cda848b31746268b591799031e139884d10a620f484f887b11420dac6408bd1190602ac202857506b6031a10bc2451746085c5be43a38e5626945b28b210a3e063c068942b167e1dac6e587510dcd0e6e5d48575171d0e4e4d28b2118762cfa1c7cb85181200b46038c2e84e72dcc6418b2517dd09161f8872b172a2ea41398b8f074a0ef20f8c76b1329038602c81fb0c722d2c60a81f118f20e3c32281f317360384629852109f20d042e88839014602bc53b8a950f0a09145ad40e1997a10a431c8645036e294c1ab89ff1a960d845eb83cb01c2327a1abccbd0f8218e432285f5036e186c652856516e61e042ba816d109a214441e81890e6a226c46b88ed0afa18ec2a184ef1586184465983570fba08041e69344871f07c463c81fb1696016430d8439179e32e431982510fe21934327838918a615cc65285cd13a608543418c9f12e6068c64d87f517ad0e261a0840d0aba1d6ca3441f183f62d2c0db8c1500b210840f98b9b06d6063c42d885d103e0c4c0f88cbd0f821dd48968ca50fbe27fc629839317ad07c642d883d03e2327c22b871686270dac42e881f031e186c65c8771215a15dc2de8ca483e30e8c4578ca516e6314a09bc4270735016631c886f070e07cc299881d06d6427c44f81fb1036016465d83f103e101660f98533103a063c0fd881b0bea108c55c854306d6217440f888d10be220c42d891d107a016409b863910de186c4039397182a05841c48313071e03bc629438fa72e05849c6840904d2277c1ea897681df0e9c077431390de0c441894389826e18e44378dbb0c66186c3f6876b225a168c65284890a6d0c4e11b86330e0a0b941e3838f07121dac1d387f118a60f541e5938d06e61d1c37140598c7221bc1c381fb03e614cc40d881d06d6427c44f8bd900b232ec0f8cb43188501660fd81f30a6620740c7881b0bea108c55c854306d6216c41e88291ba6291c02c809f100e3054299836b1052217c441831301aa14cc1b5885d103e063c31c886f100e18cc8df876303e2122455f8ca490532f5c4038bfc903b18e44378d49192d206e5a5880716ed1fe63df922081df109c07747f58bea26ea16ac36b031e06e41f680d1074a0cec16a47ef86d6427c44f885f110621840c7841d062a09fc202881d05c6172c1c08dfe8a6f423c29b850525911f6e0ce8c528f6b32943188c528773327c2a28c9a801f003c1dc47b399fa05b463944e7876231ca007c00f01b50dde2a28ce886cb35741bb40db8ade036a0d1c4110c1a0e620ccc7c90c5e159c6c881990346139c1b2479d8bde18d20cec19d142514862908a128e1f0fdc44741eb883a07aa370c3fb1651084e2ed82128627108418946459426516a28bc60b0dc10f4620e870e816f02dc28b42ab8b320aaa14ec0ed0539086e1e8821a837f06fc4fb42878ef22a020a1c34f028502be057828683d300fc26188f50b06019c0f486870c8a120a1e2c3c5218d0b5621082d48427174c109479991fa1fb200cc7cb00311e4e20380111966444c37586b714851e467fd826120ad1e2e19d89a48f03187c48345c38b862762035c06b0cd51d861d389a48eb30ed410e83211c950a8e3178497246a0a8a38cc0811755056627181588e2f374c5eb45158aa61452387c42b084e306a071c19701c51c2619d945706d51a4e21a89cd0d2506860d081b489cf070c27346c183d633b223dc5f50be22c7216bc3b1127909ce1398b8482f72d8c21a817b003d099e59786c081ef))) (q (ReplayFast.packedGroup 6 0x18e443980dd056e2a3c404857303ce32940098a4481bb435c31c80a110e6037473692dd0d0218540de81c5145a036402c8135069a20648918153197231044d283ed0519054e51680d90c7221cc1a78809151630544a38159068504d60508a2d01b218e443981351cb20d0c2a485f102a6216462041539012216460a4135826a028402c8ad30c7221cc06e84130c2a28b465c80d1073228aa09ac639014221cc06e92dd145a03644048577151629f460a8c79128e217c06f84270686220c10a85610e0a440a06ec0a10269036602c860e8163108419d83f7036e4ca4052827f062e21344298f8b10fe21ec2e587c30f8a158417282a501aa036406e820f04763634110818902a502860fa82571412435c0d180a100b2206430d82571cb20da45678b21172a11ec224833b016210145d240b18c361dc45c280b107150da60d180a100b2095c72c881906d20e7464a80ef18810e761a78577181232044d880e086d301641dc839d01de2bea0d1c0a1136e0da4590805904ae028440c8bb90ae6068c5d4436986d2028412b8e5908ca0da412b80a100b2396440c840713b6068c2f683df07a20c4490c43df94da216459c43d18ae630bc0e98cda86d3016405082571592016440c8b1303460f42050d0d701420f7c12b8a0913b62c8459c85ed0c2229b442c40a1a1ae0f7c12b845113b61744306861106d22e545dc80a117510da62fa81c500b2187c1b4845504ce1ea4426909f1a56302c6188c290846253c3c089091841115602c89b926520ddc4268a0108e90dde30f81e686d30da44f0837688a3448c1ef8257080e486418889db0c1a18441bb8b7d0892079c30d8bac889315245d14377838a0da44df88c90ede30d21b4c61f06d20ddc39d8405938a250a1efc25700b20f7c5048ac887bf095c02c89db0c1a0f7c5879123162601641f7cb0901422be21efc05916260f4602c857316110ee602c857715f1095e02c8a21143a187c86b82571a560ee442d883d00b228842fa8b7307a21ea44a188230a96027c32a8983136a33aa1e8d09f11d61c2a1e2c96d156a01645108d2b01be109c42f8883281a15821dcc1fd156d0da6986919306d10e76570857715d10dde614857318450da61fb8da70dae0b6e5b98be0853b09fc380428d874a139213cc3ed07620c9422341c78efe1eea09ac0592201041e31c838680f70fb403d40b185b6224202cc2030c7202c432280b100b218e443981071012341c0e3813504f20ef209ac107016201644048d07224628ac1d2863910e6071c72c8a8b07de10640f98a2d051e04d46208f6301aa101413f8a85113d071e0588059038e041c058863910e607ec54780591012341c0f98a2d068617c48918a2b083218bc0bf828d0c1a159c0ab85c7120646543cc428d8c3e33e43c08b730312213441e909f11da078c06a8923199e0ddc31d4279851a050a083c10700b202c40e3c3bd03332a5c0a1410780b202c465691230c5e18e443981fb020e2a3c51580a1194a18342b385c703f21f743a483c508a1041e65c80b1820e06640e3880106d202c48fc93430a4206743ef87511b9607cc5c884bf0ba633b467e86d9146229e43de861f015647441ce849519a502c608383b90c2232cc1a78369038e20040cc87c703f607cc25f8a310bea10742a984e3053a18b413c8a5b19fa1ecc0588b730f020f8477e885103121bac23088d7142215f42b185b487730da40e388010332041c67681f3146210740fd84bf07720f4467e43b98c3e2dcc3c0884d0312427c0f180d51246233c31841f18a2207c20e3c199020e01640e383690fb6327c629814326861f7c3a88dcb03e62e445a58ca50db229e43de80ab01e62e748e8839d0d7a326a0e3c3690332041c3e381c7196618440fd8b4b03e6138c14e862d04f228c45ce8a5b194a02c45b983e1109a1bac84f8a1107be16d451b8454838f06641b4834f020e07ec5a581c713fe32940f98a31173a2dcc426909f07be28dc33685d11a420ee21efc189034a07842118c78838f066408381c707a318343a78b930ace112494641c7838e0da464f81fb169629e40cc81f3173a28c40798dd3109a427c1a78cbd05e2062449183b987721ed20e3c36914f207ec64f8199069e041c5a581f314620f446e9884d213e2e740f180d5038e0ee43da860d0e9e4a3c5c9436983320c341e5877f020e1a2c1b480e50d3e1eea1b4c199020e07c622b87d4833301644f3819918ca435c0a1419980b2279c083819903e20a8e2888ce083e307c486b8c3483e307ec5b581f108ae2fca0f8c41b062a38ec1d28ac083330164656410780b218e443781f1262a041c0a183a2820f041c31c886f00b207c498a8369100e310c54983ed224620740cc81fb0712206c5b9883d11422d0a083c63910de01640f88369100e2a4c299861f0d16291c6dd82a30e2233442a281fb103618c40838cfa86d30da431c886f00b207c41868417152614cc345877f0c5e066465281fb10361e040c48a410b6a15b42b786e30aa60a740588e0c86d318e4437805903e22a4c299861f0d1607ec40d8dbb05461c441dc8631020e32920f8c619100e342205cc3f505bd016631c83df00b2080c322405984060f7c05d8059017208fc0e487df03f60f7c25f80bb03e628c41ab8801083a33f40f88c9886af32f46528c7908560da211fd1f918a5) (q (ReplayFast.packedGroup 6 0x2dcc426909f0bea34ac23a80b51789074e5b9883d11da17d40e9844916fe00bc5d7863a83a72dcc426909f0bea34ac23a8bc7016b02d440c4159802624dc6178cdb1286213484f81588347004c994883d11da068c0e98449026e2ef43e0861d0f3a2e145d08ba3175a09fc214844f144a2e520e9d329107a23b4426909f00b2187c695879d08ea04dc0e9919905e2307c61a80d50312077e24b912f1a4228a42e8869083a7004c62241a3a652213484f8013126e30bc0acd30d1751048602b810103ea494c20380591cb200448898cb30c221bac3ee873502422fbc2ba8bf314221eec1988bcb0d4611342db841703121e04123412180ae101c30887dd0e6a444c36c810124a602e422d932910a220f446b88ed185e15d409085c30f39048660f87931869040605c8057080e004c3b281010bbe250c426909f1a56041e0fa89f28203004c8898e590db2116c53240b983fa015c009805908de494c09081f5159e06e45688ac9271205b45b9884d10a220f446b88ed020226dc0ac8107160a253c58b87c101622c0c5878a2501722be2083c01300b211bc02b840703ea2b3c564925302422dcc426909f0022444c30887dd0e6a15d458787930f061eec59386a30b2e16dc0c4878105e2108c57e410180b2004c02b846f03ea2b3c564925302422dcc41e88ed10a2235c426816d271206e45688101020e2c140ac8819016a02c43e088a882b3016456d410780260164564805708de07d45679253024205640c481a28203041c02c801300ae11bc0fa8acf24a604845b9884d07ee06e458b87c115ce040457c41a380ae004c02c846f24a6048420380110c221f7439a8575146e2c3a0accb73109a427c3c082f10939048602c8b08820f0a4402c80570662496202bc1fd00262abc1fb805914320ac40fa8a1b0c3e05644db8a6b2652213484f805702721bfc067810708fa0dac211843703c218b40c48715146e048416f8a90824304844eb9180820f004c02c8a1903ea015c09c8549056205644db8a6b1436187c0838a91129e04dc13d8a25086d041e00982b103ea056402c8a19136e29ac02b86ff0e2a04e42a49329107a23b4429883b014a17d41a789cf0da6041c13d822b064208742a68d5902461b84783844b04ee09f41678a391e15015e0098059143205644db8a6b2652214c41d884d213e029450d861f00ae11f41b58423086e078c06a8d6104f6152c99340578026016450c82b102b226dc5359329107a23b4426909f1436187c1a781a315221e7413d854f144a1b4c09b82171a3a466406a810f1706087402b8ea88347004c02c8a19056226dc5359329107a23b4429887b014a17d44e786d3020e09ec2b486d914fd05660098a1b0c3e17d402c8a1915124c3442d909f107a23ac4a193290f522dcc09c8a6b013e2a4440c8107130609ea0a9cad717a504fe9d6834c823f23ac47688ef213e20f441d9199023e2cc43748d6316a901ee1d2807a826f186c0f3413592864ca416d411fa6422dcc5f841078c3618d2080c27f1f1502c62b2876d0c75028610087ba802702c400980a11bd210fc134803b0e9a1ef2050c0b10142004c07bc0590c72014c10540d180b22bfa058d0d701a207bc00980d1014210fc6f480590162206440d80f7100e085c65289d704d103de050881b0cd2004c06893f1027e01640598cbb18860c7420c83a5088e228441e8b7312860e2407b8a4681a3435c06840ef80b2082a068c0a10a660164058881901a2201c60a810701de2072068c0a10a6601640588819016618e465d8c43063a03441c3813e8163435c009811f27e2028409f80d30e0a37a43b5882900b202cc5698101100e305405881ef1035040665d8c43074a04049bb8948823f0284299811f103a435c050882900b202cc0098ad3026e10dc345870501c204d209bc423067606e4050836b01a2216c65d87f9182904d620f8c14823f041c050c1f503fa0282070cd2b01be109c1a440dd823e4a1c0ef40a18026037422b80dd00b2100c08d832710320d3c09a80e10026016440c80a11776085c50a8ba88143004c193831100b2206405092eb142a1c141c78d2b01be216c42f883d11062dcc1738237190504d65e7801281bb435c0098bcf00260374203811b0622494c3e780a111fe110c3cf87e3101624c4486815316d62cb45908b39134a2d9409a80df084e063c3e281370d2e50aa0a9d25311fe054c5d68c3503a60a8a0a9c34f071e054c5be839b127e116a0a9c6d702a5037686b8059002623fc21b80a101ba1efc2f983f9179e05645ca8b2116fa0a745c241598f7e28540a98135071e2ce20a9cbd117de301c59641359a56216c21381b90dae1e2c91040dd97fa2eec5bb86d7188502d630d89608143016400980a108062b3c47f8b0f02360c9c57380ef0169028686b81fd00b22b3c00988ff161e2b24050840724a62c24603857515f21cd48bd40a180b22b9c567801311fe2c3c56d827f084e0fd458a87bf014202d65e78af8814306e4384401381ba016431c80a110e60adc009834d22460364547881901a61c145458a2b01622a5c05a4013a1ae186c050863910e6037415b8a8f0bea03640098e59068615249d389428027028431c887301ba0adc54780d30e0a036402c8ad315164ca4426887f0026310465c80b104fe106c5158d0505d1004e30d80a101b2) (ReplayFast.packedGroup 6 0xc0430f87c70802004c994884d213e34ac0168b690642015c2a181730c22179c88987dd0db21d2c39682ef04fa0f0c44281e304e603541b58835140d015e012805908de07f41bb8300804b011c00884010866086c012805708662aa447f865e80eb0b6442c405780ae359413a92eb04ca501c3714057a1ae011c02c83310049011e023805703ea286a02bc01100ea011c15880591432110c0178415057e004c465802d10322a4414c827b10b2152409c868d0a8634ac42f888301be100418d80d300ae4862069c0591432004c01680df03b611f49f3818f046e3e443f48f4480af109c4658057046a209c1738705134614ec8dc80a080eb016400880471432187c158840114d6034c21787d702ca07f45488aaf1c46213441e909f11da1e7413d80e5086e3f9434d847d0846078c0f080d503120f9424b86711a4206d40678a290bc617940c08d8905f20bcc03a8a9a81cb0164008804714320ac453580d30fae2a4421781fd155e388c426909f014a0fec2008565026e0dac2a1854908fa04e407581471ae611a42f440d380b200440238a190026050c01686d703fa2aba023c04703ea039450e40478022034c02c80ef005e10dc21980110802004c51088cb089a00b41888d2b01be217c42e8883111a011c22e834108024bac128870524d206b42af410195f2483c2d540ef878a039600880d3886618cc134833d109d0046008801303ea2e3a061cb8f0173034c38e80948023004c0618407016202e40088e59035207f4009892b10b240b40164011816202e407781fd0236039441e88ed109a427c0618013080e2da43cf861f07ce31cc3ce919905e2316c06a8189002204043168a37225e348424b82130ba21a442a040118a86152462e80110e36503a08dd0d701dd040659f8bcd026e3192077c1fd0162004c0168d2b10b620f4072c013167e4ca45e640b98026245486b80b10186004c01680b91cb231742a485f110b102e60588013005a34ac42d883d122a030c05c932914122cfa061c01302c6030c20180e5064e046a072c01302c60914058805911fe10dc0168d2b01be0c6c42f885d110622340238bcf00263132061c01302c6035c0098163017202c4061881681af435c01640b980262f32058c01300b22bca02bc42d09e22ecc5af4047831e1162009c057002601640238a79005e279c30d80bb1cb218e432289ff13f602c436680b90aca035c4008ced0a9218c431d84bf11d623b430a8e6d25ba427c46a866d0e6a1bb42bd846303de334c51886b706d602844d240d78026015c05d8059008e29e401789e70c3602c431c864513fe02e472c8a450c6212fc73687350c2a36fc96e8cbd0d9a27ec113863b02c223ac0f78187213e28c453e82c1056a46641ab843501aa35b2023c01300ae011c51880d703de12fa06bc0b10026015c0238a3107ea18e432280bb014a4ca4429883d10f6228406b8801043a0c8453f8aad054a1b6460a83c7172602e438783a726da31e206bc3f5197a0c8c10e821104f102d6352839e808f004c02b80bb016a104c96e834f0522011c73681bd00b20cdc06b80b1064208742158801002618e402b864501761d0c340861f05221f1c7db83a718f2039464f8a4502be02a44a38467182a035434940e58e861a0437580e504023f043f28fbf12ce1a7c3d040d7869e0a4402382d7197902e602b8013194a200467e40b583b618e402b80ee8163015c00980591531015e0fe80b5016226dc59680b100ae07d45908407069e02d44db83550172016410e80d7019e2d748778f0881af015c20386110fba1cd488986d90dd6004c05883011966004427680b5043a0d3c4db8355085e11341889253017204043e0842b01ae2dac3c187bb1fbe1a7c51940d79322004c10e830101ae1adc7e180a10ec1035e5b285650c3e06e4009821d07ea17bc02c8b530a961e741138ab911d623b408f816f02ce015444d887701ae2054153828109c104060098b790163015c20380b5085e02e402c810124a607d422689b706220484067815916fa2fbc0b68135107a23b442888d7109a427c2fa81b70026016430f879d03461f04178919917ba2f9c0c480d50162077c5f941a3826a20f4476861f0bea1c1c31d4159817204044db805724a6048409a88511112214c43d83f7014a05640b6821d14fe0a9436c83c71e224e6a0acc0b9014a04044db805724a6101c090813510a621ec41d834f06aa336c2a48979043a29fc0918cc31e0e1b6413b939b0e2a3c2c3a18a388243015c0fa92530172101c00980110c221f7439a812117de2dcc2ba884d107a2fcc84f88ed0f261e0c3dd86a30b6e06245be861f05e21e745ef412180ae101c88986d9017202945a793288203015c20380b9002604042ef8121136e2992090c94310a22224429887b014e0fdc190821d14fe0a9436c83c7260e4e6c30687350eb20d9c0b68cf88203004c8898e590db229940528b51265102d605c8057002602d4180925303ea2d942f7810114da2ce442c8b208203015c00980b5060207d405c84071cb2444c65986eb02022ce45908d2b10be220c59680df08520fd418b827f0a320ce419d89a505c610b410093f28203004c5bc40b58172015c203801300b206dc2fa810124a607d409081a302b205b45b9884d10a220f446b88ed03a61f0430e80b516fa2e8c0588818816b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c020b7c0df0ac1059e008820718cd05963ff8c7282c703ac851415f802207dc6334159802207fc633414796ee20145ba40b1816602a605880a8824b024c0928da082870a1489490b2827f35a445c41398cf247ca09bc011040a32d207ac7cb0f9a008a009c6b9002609a421980f5040a2bfa07ac0f50d7209a4219801315c61adc08d82490632081419a935b15f103d635c801302360814573401399921ae44f580130d72046c07a813714162e0209bc0f5026e004c35c811b12ea331c13485d10c1210cc4198b331822303c60c8c0101f503d609b80130d7225d4210813901be331c13485d10c1210cc4198c9f197632b45a580f501f504e65058b9a826f1ae40098ae3141631e209ac7b10fd9004e35c811b064a2b8c09a8c09075615545718c09083225d46db880f0c12310c00983f30b1504d635c811b064a0414221833515c61adc1248555101e4d6c64b89eb1a91046e08d811e8243181c336411f887a49fa08dc777262104561e58f3c821f019c2534107802232c2080c011196203be008820500e6343c0088101040a01cc07781f316da33fc6338bb1020e0e1c64641078022188c20e87bf031e260416a8c3b272e33c461c876b02c210f49c387f1053e1762080c011040a0df207bcfe323924032077c0ef040a21ca07ad193239903be008820500e503ae1148a8281cb00440ff824081c3143c93640dd868e037483884b920ad037625e929881b30ab489540d79d76403c08a8f1481a7043c7a440d18922044408c8e96818f43541a990e2818740943d6901081772aac57540b98ef62532059cd1919721fec68d40b1900a1fdc65e40a99a3a1ffc65d4031802200c458840a380222c4204ec7fb177902560b0858080eb0c7420d92a526f901660ff805780222202029c0110481011e9e28c5c805f138c8d9402d8e3a10f468a40258812196c32e834121864b4c112401396724f1461340118c72004c008802d017619140129343047d00960098011005a18e432280bb00b200944008a4923f212fc0ce8dcb0bea0fc467686d91b4e22a40538853107a231c47683be804b004c0128011005a28c404a843b01761f1c31c864518a614843a88dcb0b9e174c01789fb037e0a148549381068a07b407a8d6d03360b0404e402f802200b45a58013008e02ec31c8645005e0094518809500b229e409b813e808f0044068402d804a004c016804700ae0adc9a18b8e805b014c02b8075115e372c3a889f108e20164008805700a601d43a8802d1b6a0d344f894730b9e25a43ef88af21ae031a03ac0250026030a02bc0250022004c05c853280a700940088013145a2a5c04a4047804a004431c8873056e28b2016c0250022004c05c8b9a804b004400980590c72076c01280bb0c8a00b436891f8805b004c012801118a618e432280bb2686011a012d0d700ae009403a802d005e076c008801300b218e431980530a222f3c22b81f103520cfc063834c805f00440098a45115e314a016c02500ea15242a181db0022004c02c86390746291c105840b1e96184c0be882903b218cc86b84e3005a366c382802e80eb015c0ed801100b218e405986d10161009602b81db0022016431c80a30da201d40128011148e17c486b801310b200b2051c01100260e8c02b81db01ed01d602b801100b202cc058947312d21d442f68db50201009602b80110026016405188af016601d4012840b0c2605f40ec809f03aa035a03ac0590146004402b88af0166004c03a840b1e96184c0be882903b2027c054407580b2028c0088057115e02cc0098a6900e902a642280d68147015c00880130a220e8a02bc1b90022004c31c80d910e60ef420680570a922a5c1a1802d0286396430880df15160e6451587ef0625015e0088057068617c400980d900eb216406b40578022036400983bd0c7221cc72c8a8b00ae2a3c0be8187013e211454b802c80af00445458013077a036409b8198808f01648f2402f862e0382012c05926ea00460238011014622bc02b807503ea372ca3985ed0b9e1d449a180250fbe004c02c80a9005e359446588190dda00b44d78baf08921b645de8b21172a2ea45d187750aca029c31d88eb11b61ef42ce81950636122411940a9808e004405188af00ae01d40fa8dcb28e6174c2e787512686057c054842f02ca0c443de91d121ce11245908b7d2516035426240a98146011c00880130556197a051c057004a041a03ac05700b207d45674057808e004402b94731b961d4445785d301a6232c0af865f0f7a47448738f17008e004402b8dcb115e01d406988cb02be1d4401281c90cbe1ef487391d1080210bc226831101460f749a194730ba6173c2e8861f01ba2de45968b5d085602a45f6846681bb187c6908aa50312035494580dd21de2f9a069c01100ea011c02b94730bda22bc6e5861f004a1f7c0098143055600b4695885d103e197c6b286ed135e21642a48ced19b632042b2818f0eea168203ac01100ae01d4217804700b24d0c01288cb01460f744578dcb03922c14a3985d30b9e1d443de91d10c3e2c5c456842b109a427c6f78aa480eb0164008804700ae00946e587df0026050c155802d084e197c6b286ed135e2c5c5848af9241e2ac202bc0250022011c3ef801300b211bc0fe805714ca18dc4db817300ea00b202bc0250022011c02c846f03fa) (ReplayFast.packedGroup 6 0x201458980e9a8222b543bf87bb0f6e19ec37140c1840e028a05fc207193d02be2218981100a1fec64c8c9512963522056c31d185e310c6048981167102467fd905b05c23d5a044cee71d6a0b8474d408186820dc4966404b8cba430a011c0eb0c5a428c0d69180801f01cc1018873040601cc4378081010a10240fd800f00e61f243198dbb033e09a41ea83d9094a185c044804b02ea42442b88b230045012e204808504d20f5425283d9033e36ec31987c9271e057c1b980230fda012c27481b50b3e17ac0a2812b0742246a044c409010a09a41ea84a51b7618cc044815f026a0dca044c0af152a060424387190d7d02163aa8a750f6d02060fd820300e604040f8819d020e011c402818710de36ec891868b1b6a066438889810a0a066a025c633041213a40ad402f951a439a008c5250bd5003e057802f010a14f4044834b001e03040d9930a801f02bc0178089017e012c0078085002219441188091010219642a984a70159024629e80810cb2194435f80850b9e2a7424280e3049a1e82044c00f009602fc2a9809114764b2c0444091815e00bc29e8085001e004402580bf0c9a08c40488a9d090a05dc2b5813b018f0f346724091805e0214040800f0aa6138c05785d10122031c852812b1e49031e2a9802f0b9e02b60958762812312840b886a71a4500be0078011009602fc0fd855300e6052c10180f3020218b40178089012221ca044c0bf07c6154c16e8a3b011102462a984e30c9a27d43c184a10ece02249c28d23032a1ee2044c0bf015a1472017c20300e621cc00881fb0aa602fc0258203029603cc08087cb07c615b401786590c5a003c05787790b62290429a81a50182031c22f90e71c7d003e008804b017e07ec2a980af0112003c101814b01de0242008c0af017e012c07480f30aa604b4101801100e621bc24f836c825b02bc05f804b025603a62a9814b036214f47f28bbf02f2174448d88411539012e0258131026d012e025832d01d103b6039886e81d3154c039813101da46fa025c329104e02f405f8553015e03a4096851d233e3a8c0f98329065a02bc05e80e90aa602fc09683e10bae17542e8851d17aa1024039898900960abc24d8a9b152a007c5df81970882057c439412d865202f42a980af0dea1bbc09686fb029a467c8998add255e2a540af414d865a02f403988730e8e170209bc32d0aa601cc3b180ed8c6621ba074c089010214f47f290a4815b499423b409180e6024428a851710dd0246076852f026201cc07480d503de02b4048886e815b07cc0f180f30352109c039813703f606fc1ff8601017e154c271851d0a361b6437a86ef0ba2173c0a6885b107a02b40e582c302c205644378873271e36ec51d414d81aa46648e681dd02fa07b40c486bb0b7614d466a409183de07cc0f1828f0352109c0fd81bf03ea02fc039813709c618cc3e4809105961b64341850b0a2602b442d91cd03da296c2b686e3057902b61ff8601107a24740e58b730fa605840ea873506e902460f78073026e07ec0df83ff0c0206a421387bf020a0a4427681d924ca43d4007814d03da188c2b291cd10b6217c41e88991106072c0e6809102d602b44158897101a1b2c141823905d9057e204938d271e1b8a0acc1bf02c20754080816d03de182c9984157833a429c426909f020e1074039887310de076c0f380ef0c460dac9cb93ab1a910256267803f0909011e023815f171d011e0b38c5303a60854632809518de05bc638804718be0594010c5670c0e1f1c313899902ae171c2f586cf03f21aec2ee80210d5247fa023c1d302de31c4303809518de0854632862704262bcc0ac8b3f02ce314c1f8841d0bf6082c6399123189a0eb432085430422300c18e80df088e23a44508bcd107a3964023421182ce025410590d718e5082e63787ff18a505be04a8c6f02ce2014629409583a6084c5798159167e059c629809510b620f49e28210812b074c10a8c6502ce314c04a8bcd02de31cc1788189146e0484105416f82ce314c1098af3042a319420e81d3262a2bc469d8c02812b084c579816718a6056459f81d3042a31946d98c5d278a213443f841d012a31cc98a8ad518061c140b7409584262bcc0b38c5302b22cfc0e9821518ca36cc62e93c50646214446b8853118e20ec05385ff0c4e0bc43fd818918e2181c0278993198e317c2a18c5b08c64eec09184ff0db201dc2e487d9036a1cd404a421584262bcc0b38c53083a056459f81d30c4608546398217078247341b581e1180603546268189086a36cc62e93c510a620ec3ff8c6f13ca086c5e687fb18e2181c663897918b5086e601843503a60a143fd8c7113f604841778cf2842f059c629821315e6056459f885b107a4f1462e8db303a50856311821315e6059c6298159167e074c315821510b620f49e28c5d245e056459f885b107a4f1462e855103a508561098af3261a2332109c20503a508466d98c5c84171fec63840118022087a05ec011017901ce008807283fb004412141f580222caa0f8c0111a1d07be0088ca283db004465541e7802233fa0f1c0111731077e0088bb083b3004452641d5802231420e9c01118cd07260088bf4837f00445a441bd802230e20d4c0111825068e0088ce2833b00445b6419b802233c20ccc0111919061e0088d0c82fb004465b41738022)) (q (ReplayFast.packedGroup 6 0x1e4439405183fa0b4c02980a3001e02fc197400f80a603cc0cc81fd020e106407680a300e602ac1f980af008e07ec0ce800f03e6077c439805126c201e60798199113e228484f883d06d6429c0f38161031501460fe8107014602ac0fd819d001e06f41f980f303320eac9ad823716864aec94a926126fe03dc450901720263aec41e84b500a23702007c1f303fa01cc43981fd03f6077c05780470156041c07687c9001e10f418f81c9016e42a414280e700f20c14389934d262a1e9c6448156801f07f408381bd062a003a057c1fd016a041c079834f015603b40e280ef0c5e2014057818703361dfc3f68db50e8a1d4c371400f801e0722076c1fd01d903ce02980a300e6080c07940ed80a603b4051411f9fd2047c0958eda82cb1cf439f8cfa82bf181c039415b8c7e20da080c7c70201054e02780a7169502968778153014a2d120acc9b300924e620a6cb4b16f21fec5bb414b8c0648fa0a2c547009d00663ee90c70032289a09dc40f23f504de6d081d0826b00fc8c5405783ee07cc02b412d866a4082095c4b11dc5047e25e855682031f2405840f3870e21ba04ec09d177503c6343895481d32ee4060c805177502fe102800e809f068c09d8205017e011c64f80c119c203a4027812d1901013e0608ce101d2327c1d5804e81d3068c05f8047193e33a43ff8ced01d232040808cdb100a0f4c6758ba3087e198a074c1a3017e011c21c866301e103060518c9f018233a40a28ce9034602fc02381ff16ba327c4c3810119b617ec4028ceb0c0e103440780f303ee265c86385430e962e8c61380df063a23a409b8be68183068c05f8047282203040958cec8183068c05f811f008d02fe1a780c1017e068a060c0470346081407480c119d103a60748ce1034607dc5d180a307da0ecc3ff807519da435c61340e9834603a409a80c119d20ecc0d1844303fe2d741f6841d088e228441e8b7319b604044e581458ffe33b209ac0c119d2068c0518323063a2f9c613813519da10f427e80f0826b1ffc67440c1809e0e940608c80825b068c5718ced023f21b43fd8cea8183068c5718ced0182011c436813b19d61fec64f40c183460ec405f404f83460304023812d19d6181c0fb8ba30276327c20e811f009e07fc1028cdb16ba028c5b98135107a320445081a51c4e052a08fc11f028a320208fc1a303fe2d74670813b03ee2e8c0608047023e301c66d41458276327c0608047034604b467581f71746081405181ff16ba10743038ae319da051466d8b73109a20f484f88a105e2389c0c4814b81422f9a0a2c41d13fe2e4c5f386d9014a0c8c499412d8346081c06080470346327c0968ae303fe32045ae811f026a336a096c12d193d03060d181ff16ba04ec0608c9e8277081c0d1412d8ff633b2060c1a310da33ac1f8820503ee028c5d1841d025a111c44f88a1213e20f48be8be7034607dc5d1886d19d61fec6768ae3033e03046404135834626045b98d7d19d620f439a88a1258e2f9c5a08134823f327c5ae83ab025a047a09ac205014504b60d18205064a028a08fc41907e2111c44f813519c2047c0968ba2826b427c0d1836b01d104c620c8b46825b068c10280a30c06159c6ef8047009e33ac3df87fb19da4c546c88c27031220ba027c04f035a26f208fc1f70345040664f8c8119d20404023880519d6068c0fb8ba30ffe15dc676802119c1040664f8ce90fbe03c64028cea81d307dc5d140c186d6338205ac1fb033902ae03981f0814702ac56781f7014502ae051820715fe02ac58b80b50ffe2c4a05ac0e9162a016456480ab162e1f0457f841d0182028c05a8af9074a2cf458780f1009e2c246be873502024b1c56d4101874a0cec38785fb134210c403d40f181d22c5406080ab162e02d457c8aff074a2cf458780591592189420e8189035a07844de885b1cea2c2205ac0e9162a01645648aff018202d458489ff06c22b6c0f58b04816b028c0748b150c0e016456480ab162e03045b9884d213e0bc40c480a100b22b2457f80c115b20d8a050c66d0e1a195c3c280b5014103a60558b170ff62bfa055caff0182028c3e4862b01562c3c0748b1315c64c543bf81ff061a2be456483d9074a04040788b15015e2c2430191ff230216a439c40f181460c341e583d50c0e0a1c09b90c681d302ac5878aff0182028c02c8ac9100a2c54891802107dd02ae051862b15fe030402c8ac901d22c4c40283b30aee15cc58a8af91612181c09e864115b604040788b0509f602ac78e410195b62bfc20e812d014503a602c8ac9014618ac0608ae315f230ec603876b16121fc408f83cb15ce352c16a87bf1629030606080e9162e040402340e981d22c4c051820715fe04d40518047040e2bfc20e81ff159204c40748b130c0e10344cb90c70eba1d2c4be8b0915f20f4c1d68b0f026e2b6c096cad31c7604b209bc17f13d104d64028b14826304c4060c0c115fd04c6051804701e62c540748805162503ce303893881d3011c0dc80a310da2c540608aff07e607fc56486010ff62c5c5718af901e6216c41e8dc101d22c3c31181310f6e1ef43be8013055104c648e80a310da2c5439a87570fa62c242b28d5109e604b66d98b0481d3028c4368b1501822bfc3fd80e9162d04ae2128ad48203028c3fd87ff162a21b458940f381822bfc1b58b0f0146) (q (ReplayFast.packedGroup 6 0xf541e582c70d860264876805281331b94932891724bd01fe29a80bd0d8e2342021c1ed02d60774142802d005e014c08283110086026403f83cb060604541638add1ed2032c08881091e5901fe188810503ba05ac021828527f63cec0ec87a080870a1476b93f900ca0b2c163808b082200fc8768a8c805b0c44017807f00a607b40828043005a43b40ee816b050a18fc04f80991dae4fe416580c7058e2a341e58648813f0a14314853127f60f2c50b814303ea4b1204cc28506120c1c79d8a56805b014c0f6802f008600b40ea810d21da026404f804f016a3b4a086c0530622077436386bf0d4623440b586c30236298408681131e5205d4795410d9dce3bac3f283251979027e08980ab1e51026679781131dc5010e1888551008607740b58683050a03141e58411151a47cc99e4043862235bc45982cb03b900b601781ed00a60c44016862921da07740b5828503e64b649fd83d5079604541638a170542263c71786f8805b00bc02990ed03da07740b5828501aa150c02981ff00ae0c44016832502a6056a017c05303da07fc02b81050622027c01780d503ce033c6b49429013200b4021854302b5010e017810500a607fc0f3914f008a010c08680dd02aa45820f3cdb300a5056e192807d173625c465e410d80724e7a017c05303fe04140178039011635a4033890e81973d6c7ac81791eb9025e7ab8f5902de3d72017c05303da07fc02b8105062207c408681dd02d60a1401785510e5e3c846b4947907b607cc04b8a6101960d340d5853e8197298436185b702b6261433d88d0812f0c440f6805700a607fc0f8816b005e07cc0ee8285020a15446b4947907961cbc314810d0c7e025c0f392c50de607d418485411a26093427586af019616c41a683510a7d07d6293912b05dd079e234805303fe04146b48a8d049a3a8a04bc31103da07740b5828500a607fc0828d6928f20f6c1e5872f0c520b2402180cb012e17ac68994771d6100be0f6805303fe07c40ee831102d6044408681051a7a34fc6d993010e360a143148d6903ce51e406e83cb132600bc35f897f107d079e6b4804524da032c0f38097029507c602981ed03fe3a6c08c8105062207740b58f5b03e23d5c0ba8f5903e7472432541f1850a143c0628d69079651e20f7cf2f1e5205bc79541ed840e014a0f5c32503aa32e439f804683cf18a40f190a5242d078e314876312322c320efca4b1971073e0e7850083bb0c941908bd683b342e456e82ca83ab0c9465241d39ade003a0b2c03f09061994326816483a3155400741cb81de1da2008c529002107267cc90370b36411a0e3c49702ed009621a802483831c9c14a41bf90e21b120dec607016106e60e181c1105902be01f80ae826700fc2408603026506a620482cc8347148c825419f82d6028a0cec4a90d69066e254846c833312a423541978952124a055c4bb015501f603e80aa832b151c055418b897202aa0c3c4b70155060625a80aa82fb12cc0554179896202aa0bac4af015505be25680aa82db12ac0554145891a02aa096c48b015503de25e80aa81b705bc09c401d803a036a04ac67d012900c6436803081e310244bb40c981064aba056c67d052d009e1a68027086d008e00781ff001e0814096931511fe2b4c22b800f1b6623fc096931515a603240568311061a0f5c1e580c50045032618683d90a7218bc3bf88bf038e36d42e885e10ace0f22056c00f0efe004c3dd4023801e03c447f800f025a0c341ec931515aa2b8c29c862f0efe02b431f8023019203da056d1dd01da06b402380a3015a05140ba8ca502da3dea096c00f061a0f6498a8ad50a7218bc47f877f0f9236cc0648db50296199c07b85d10c7e45fc05582050146051409640bf865e02fc19a41778aaa23c4663417594de2d2a0b9c5d30bb605c6320800e823f181400740e78bd6034e314800e81a3034424880d31d75035e06b811f1d0d039607280e682df1a7c8e8841113d21ca43ee416b864a0c6c60a41698b12049a06ec0dd09ba02aa0b3c4f5009d03c658c80aa80e7249c0788482806301cc018415f82be181c0184003800622cc932850721e5059603385250296129a08fc11902263c6a05ec4db023e02aa05bd251015502d623180aa804b42a401240ab816a326c1038203015502d60078db3001e02dc08380a302ca31fc02780bd016a333c4028cd0817b02f40078167027a334a0b3c0bd19a602d4667810702ce003c22184390cc6011c6c78c1f17ba0ecc17e416587e2106405a8ccf075a059418e8447114220f49e2804e82cb059c60f40b582ae04ac5a98167001e05945718c7f020e110c6c78c1f1606013c9e2883d114201ec62d886d0169059e86b816599a602f605e844321fd02f600780bd02af36cc007412b83fe003a05ec0bd0ffe333a083c205001d03de3db83c90f7503ce053804e817b07dc1028ba1017a028a077c5d1279103b6313829281cf2b1c8778b3a81cb05a44ea40bd809e03944368047083a2d4c9e2883d114209e205bc1ff16a502d60fb81ff1b662d4c20d8205009e2e8405193c501be213484f937d03ba2b9421b40af89063b1c24040ab80a605ca03ccb73124217e2028c04702ca34643a08cf8801f07f408380f30332003c02980a300a206f41d580ed03e6077c20c80ab017e07241fe80bd00e60c440fd8447033a) (ReplayFast.packedGroup 6 0x6242da876b048e1f9a121c07903e6087c0958b7680f3090c122824904161b6408a87fb0232055c652804f00f2270c07d8047182a2134a08808505de00ba124c12b048a1fec08c8b4a848f1c1401742458482045401181f3043e041c36c812b041605c42e9811f048a013c5bc8cfd00f2011c04291f31b3e0814071867e848b04640118cbc8487008c0f9821f00ae04640ad4241822a07cc08c8171013e0072115c567045508fe83b9081030e417211dc11f02e1063633c818c8473041c19b403b8cf600ec3db4237816a013a11ad01f204205b480e423384664144825817920ad08ce119906102de41c2119c16d030e419a040cca719420ebc0028c74801f020400740198032003a06cc0d9001d08c6865800e815f02bc00741cb8396003a016c02d001d05960b2800e826704cc00740998132003a115d227001d078e0f1800e838f071c007402f805e003a113ccc9001d01ce039800e844b137c007417782ee003a013c027001d03be077800e8297052c00740ed81da003a110d1dd001d0086010800e8027004c007421f9326003a090c121001d08764cc800e843725f40074217932e003a10ac941001d084e485800e8423243c007420b8e72003a103c9c1001d0816398800e840726cc00741ff901e003a0fed399001d07ee8c3800e83f34b1c007413d827a003a0fbd151001d07d63f9800e83e7189c00741f18c06003a0f6c62b001d07ae2ad800e83d3156400741e78aa2003a0ecc63f001d075e31e800e839f182400741bd8c0e003a0d5d01d01563afa0d2c5070b11065600784970f45057e007862701b202c20aec52b15e9056e04e8b9a816f136405b4159998e003a0a4c8f300164812066ca250291026e2ff883d1186073a040c09b0126434a03fc683091d00ae36a82cb0d0647ca00fc409004a02043e6830f020100662b78768800b06940078107040e007c066807f03ae05243618019005602c4103863f0aa204ac316899f000a036620892c5218e27a43938a34800b040427d833300a6128c29280050b5a442c1338f188057003c103810700560cdc03f812b001e154401584fb0c7e007c0ac899f086a00640a486c3040e040402984a30a4a437c00285ad079e288c93e92c480570564007820700fe0524080863f034a033431680250822229c86385b50f1a27a200cc1a5001e01fc0a48207020218fc2a8810703ae007c18880d902aa02c421a802b21560a14208801881b30c44007807f0c7e154408381a5019a081c3168ad30056056420892c5218e27a439380d882b30694007807f0292081c0eb80b08293069406687871bce476c3db40bb81760c7462140e38236028a066c79510f103167dc902f04da406203fc00f040e18b40628640803f003c39c815d0f2a06940078567019a273c30193e101c6081c083862d0a56149408085ad00fe070c00f814902b2489c094916b139211e419b800482ab0774051415383d628fa03fc07f0c4e06940c285670b264ab473c81e9244d050e381906c824b161c93340498a0e01242c2916e823706540274119840e003a028c37500a1045e765903302ea40da08ac1070145044e00785590145044602f829a821b0434828406b80d6407a086cedd02ea4182082c147169503fe07b80c7220e41f207ccee502fa41a2078d0d7182d035e83e906903023b92068d059015641f2065cee520b205d483440c783164162062d123013e06f4007409f8f0e0694520407f801e057c0d285d10b9e16d43c38207130e02c2037c0b50af901ae75f81752039014e812901d02de407a021c6c911ed00be313909f12ca4662016c01309b500760b5804300a6027c3148993005e03fc07c806f0ed607fc02b802d020a0c44043801d03ba0d3403f82850c460c945a58c791976108c1b5818f1d8a180442d8047107a247455380f08087027c016802f00d60c44021401d810e0074416409f80a61554016402f80a6015c01681050aaa00bc0d89499069a0c9418881dd02d601fc63c930105d61c144968cbc80df014c0168555013e0c440d8806f0087010c12d409f80a618a4016855513260314082912f069a015c188816b00fe027c06a8325260232f41688c78818b46d40b5409f80ae01fc02981ff064a31e465e8cbb1696063c66c877510b6262c7cf404380a636cc01685430086027c043805303fe015c0888117020a05ac03f8f53024a08640d8801d1dfe0d340c7832518f1027e02981ff00ae00b40828311005e027c06b404380a607fc02b81170232150c0168105008600bc035809f04b23a0a04fcf211ad2453c0498045026e2c640d54043805a021c02981ff00ae04442a1810502d601fc02186291b12264c416801d069a0c940278c79169632ec4b18cd88087014c0ff81250a86010c08882591e8902663de90a3015a26ca03fc325173500be18880d1008600bc12c8e9302223aca021c05303fe010c016406f836201bc335404380861aaca07404380a64724082831127f209346ba800b03c500be188807704e20342016c02d005e0c440218d7500fe47240aa80bc80ff0c44017802d03da07740218d7500fe05ac142830707aa0f2c21e8115058e027c06e80c501321bdc058409f83da05ac0ee8285062200bc01680431aea01fc183811500a6439c04f88251519027e0f6816b06220774142802f005a010c6ba807f060e)))) (q (q (ReplayFast.packedGroup 6 0x3941c680e30e3d03460de80d1218d03fe79a87231e5503e608c80f7820e0d32076c3ff036e17f441e891d1aa2073427987d281cb0b2c92586da81c70a240d440d7a29e078a068c3cb24e9032e0ab803f0cca031e9028385090502ce1998ad300bd01266a08e65015638c2001c003009202cc0be90728007000c02480f920c902ce001804901f23b82024c00301ae000c06580490cfa410412f92032009012600180d70196238c7468d4d03d239a476781d700923a7c09581e711663ab41ac80a3009e011c8a390ee8093012405640039dca01f40898ee50006062c83940af823e079c916400382ae000c0578e771c7a19f433040af816602bc03e8112816702bc05980c720a902ce05780031cd205cc059814b220e03fc83d40b3829241f2057c0031cd23b547768d4d0cfa055c23f848303e2002c47981f3015e48fa001cee501661acc00188f904c5000e07b90731cd207cc001826f1fb102ce35980d0815f14940b840938d3e474409c81210a561b0c2988176811b40940c3901c80bb41ac02e905a80d3034c0b840678dfa1be4159864880ab015481b405f8356409202dc10d00b63b4c0b68eda80bb05d4773403387620eac624400f8d4a1a84804800f1dd6097c823400f83621a84837904700ce1a94804805f041e1a7c844868f1f4e003c02e905f04a63f7c097835d1ec23cd41708033011e08f443581b31022053c7c2405d8d3e0172033c69f020e019c10980e280cf1a8483c405d8426397202dc10d02fa062c8254055a07e05bc8194019a00641fc1708f5c800300040838009007e06cc02a81b1020e0004004801880ab02bc9cf8210803313340e54009807e019c261808a800306c4084800900ba0064000816f00b60dfc02a903e80b701547d0400183620004004805d001e001c02d837f1b5636a40328f9c80b706c4000800900ba003c0038e1d1c32019481b401980ba00240038109036206cc2cc84c709a20064416808d00b63e741bf903680b7083c02f869d032e22dc034837f00b501a67b98f99006a053c408405d800e000408481b10b323e447f88069098e13447fe90030d2a017433787af032e22f40ce4069800200247f881b11f220e0c8048dd91bae001c08480651ffa05bc02a900280cb07645854009800e000408481b10366041c2cc80091eda3e447f8814f00ca0154801816f1ffa3da43b94065898e13447fe90030d2a01740594009800e06c40048f9900ca134402d4065836200247cc805500b709847d04009821206cc1158009000a055c02780b519050156361888b007616e2004c05b041e001c08481b10366166426384d1003220b404680091ee609847be4009806a0022021c81110d608f2007d16306fe0e047d34007805e000408381fb001e065407180072071003e0d881cb01da125c44540079ffe098483840018362190c0028001032252640d8864303a20012000c1b30362190c0348005105a02340dc837b021216640008f8120863e8c01a814f000e131c2db906b0d5e017408540078b3200bc83a90850ce613d40cc88ab108e064c02a8f5f001e001a000c1b10c86001424b8000800f024c1cb804e800306c43218579036601a4002882d0372021c1bd8065021208ac0958119020e16642db92fd238a1dac9fe86af072a0e443c685630ba217842f18043000e000481b8f7300ba1a640a780b39096065a021c28b122646f4185400785160bdc7ca815524e219240a987031f49000614583e9011a0194000805500ba3d6417b901f02aa49c43248153028500061bd810b1ef21a640cb88b71176431443383790326001c000815101663d9433b8ccb033613b42fb80e51f0615fc8f188d30d021c940218f7e81cb3d9439a835b06ea088c14880cf01ca3bea059c9a713da35ac7be8f830f5a1f64059410b806a053c0c9884906f2210c40888bb0fc2191c10681971fa627b48364109836206cc2cc90331f363ddc0a7810b0222190c002815f2096042402e905b03261a641bc88bb032d042608881910211057e0d881110c86125c0024111836240cc08581b31eee3e6c0a785991ff6016c0c9837911761e44088924904a63f32088c5990222412a085cf9b06f60dfc3218ffa82133d5c08381090072042c0af8067092e022a0cec9010339057e0d893ec821706c48198aef0b6e087c0d885b70d4e076408c81070c863e1c2d991c502be4072084c1b1020e3ca408590510a5616dc0838f29021641448198115021240747c3821f83761e42101c2611ff5020604083b7075632120fec6c3031b00ec35f410b8216028a0afc15f02a900560068015011503f60b7903704c23ff204fcf2f0f5e3c72042c11b022901fe2fd88d90b0101e60f9822b040606b40c289ab230101460d980dc805f07cc11d8107014607cc10f8079010a00bc09586ff01fa01fc7e2811b01ba06cc027915d047e2dd40538f2d058a014203fc49700fe027a07ec67902721b0c37c86cf1b3d027e97e81b1017901fe2f08079010a00bc6cf8473036201fc0c68194810b07c42b381fd01fa4a3203cc02f03e6055c105821f1a5100be02b811903e6087c011815b004607cc10f80791a3a01e40f9821f023232ec0f9821f022a01e412180ef02e2047c122809f085609041f88447192e013c1d293c5008e213404291f3005d0916215862503e6227c84f892505e2) (q (ReplayFast.packedGroup 6 0x12c04e81190082040c1b18046805f0744000802f22fe020438a86b91421018607b800100c2125c0998a5481a3316464b40bb81a21fec05d4021837a07fc0ac8020822b01a408f805b026a4cbc3de410d80d2047c02d826b0b5e1eea02ac0550229034e0698168804b009408a4107822a041c0864015820e005206cc0d301b1059649d81148197032c08a413f820e04fa0b1c1dd0229057e0ea811482ab077c08a40f381e6045203ec07d0229009e0838026826f041c09b41318262045203ac075022902ee08380ba82a709e408a4151938604520a7c1a70229053639781148297294408a4149820e10da0a3c943022905160838d6882874c3408a402981a600a209dd3c5022904ce083909a825b041c6d04129820e50a2092c0d3098903ee07d811482474d9408a411da6fa045208dcda70229042e083914c81bf037c08a4103864a0452053c0a70229033e08380ce81fb048c08a40f1823a0452075c0d30a81036e083810281af0c7408a40d18216045201cc1070072035a065c0f3022102660f8809880c30744030401f8232007a050c1bd014100f61f8803c801f1a8c00740c98ba2036a062c1f101d502ce0e880c8802f169c00b40a589a608ca051c42b12d5027e0de8dbe812f06f44a940958e520492048c1cf0275019e3408066811f07c42c7408d820e0294051405590ae01545bb408b8f061ab400d40898742006a01ec3ed145e00c458d402181a606f43e3821d0042008c86b817f0d86000410a803d016e16a406c408183a23a3a039c1070232435c1998ad30256033c78c4063a20e049c3de405580aa369a00cc019012202ac044405f817e017c02cc16b0229007600e81148087041c02180a280ab0fc404a40538d4a07f2025c1bd00d1010e5ff83231979009606f80f0800f051c5a64005800a00943d587a50f5e001c10581f10f3e0004021908121063994979804b0a4a02da025c78f0f3e010c73281f1045204a2021c021041601e426586c2800f001486b8025000a1e7c3d787a50f56010c3c4878f0232001c0de81ff000207440f386c3133e00f44f48952800f055c3d787ab02321e7c3d28025000a010c3c491230b32013c00386c321023b0482b80b50101001e3c4879f000e19d47608194800f420400381d10d120562003c7890dc6074433e800708e5010e0f987ed2106422c361867b044a1d7c0ff809301a100161db800502320ebc63c4005804a046405481bd02b20012012c043004a012c1d687ff1931012e08c8043004a02a43cf8c79195a0ea402b804701861f7c1e98ca4804b010c08c80a9037a1e943cf81070256015c051834d0186014c3ff842b1696015401283b5008d00963e383411c5e08c420680250096329432e942b031243440da4055982a037c0ac81570236013c053816b1041014e0218119076e32f2021c11900861eac3d287af03da1e7c02981ff00aa1fb406890830d8608940494055837a015c3cf949725860154840872703821e6c0fa86ad218e084c0ac801b08a601cc52e933e80ab06f40ac81be80a7014c0f687c90f3e420c7329081292e4b0c7558727038245b40f881850f3643ac0b886ad07aa0f2c1b7805503d6069400d4055820e04ac3cf804f01460414053809f019e0ae400e902480a707b43cf80530fda422c34f90fc80a71e7c96191a48087046493587ab0f5e041c86b80bf033e40a49199024807b041c0594037823202c201ace651c8a06046a0401b8466006c0f48059023202dc02a8445169607a405181e7009e029c09f81ee803702dc02a81b3046607a408c834d00a603147be906720ae0514096803d1fae00dc4328fd7041a415c01a8119016e014c05f808d24f20bdc0f78097011e006c39b403da0ae00d405b8ed7007a400c05f82391e76022c10782d30572025c03181ef011e3e840a7837f008500de1ac8037052208e2062c0c5019609b47e940cb818a412c05b823303d23b5c07e40c5846607a405b816f04da3f3476b820281872ee45cd87ff177902be0748b9a812b0ffc65d4009820e046405f819f0011023602a859104da09847d7816f1f59022e083808a810707c40b1405b81a6088201fc4d500b500260838119012a00fc2a1808d0372020c00481b100020d34117902520220bd413689c71f71023601f8095011a032c000902502f2407c1d088f90362442c0d7839f192900fe81081d1007e079c810403fa042050c05781b3007e04cc2408583090622cc0d983751f7202547b789d7018a030c1af8c6e828702bc0d9803f0ca604cc2f28165020e04640008150815f000404a8053074223e40d8839f028502560838119029a0254057814b029102be2cc9209036208bc0dd9020812b13448108095015d052e26780cb0d8502560838543023237ec6fe814b099e025433e8d5b0196082c3628151869a06c4117414b820e04640a5814d80020d320a5c1490992021c80e9011020e150c095814d01ae3c6427b814a829b0524264901d202213b40a5c1b11f2a08bc0a7923304ba40a20a4c543046a000490440af83663dba041c0dd09a606e404180872042404480e902505ea09b43588fb9128a1a140578167204d050e3dd910b035e325200bce15002e4bd2097c1d111f1044e0de899e822304640a6410d82320cdc8778f1882170c746224109816a40ca072c05f159601aa071c69f0596) (ReplayFast.packedGroup 6 0x5c0958b74802f00241038cb9009e021403e8015814e04ec58380fc8027059406f8c408023037c0b2804e8013002408c816302ae04ac02780cf020d003e05a8f288013015c0078157023200540e88159040e012c07781cf0baa175c2f6804f002e02cc00480130d6e056c0888041002245fc07b801d003e00fc244856502321edc39a8cbd004606240da8161126a048a011c5650c46012c08c82f110b6217441e80ed103e2dcc02385a521561dd463d401183a2012c1038119002601040ac81cf02221adc0598157009e03bc3b5801d003e00fc2448011005e062407b86230aca169446e88e1107a218c974811a802307440ac85d301de046469080f7036a05840088c010245007e0ac81cf03a2055c04384c902ee00e46ed82ff0272038a00ec11900b2059a008c16102462134492909f0f621dac35c80130232004409280d5233232f2008c1190e0a0bbc05180b918f9002600b815703a2012c0278159039e03bc08c8207032a037426980510f7603dc04381b1093200443b587bd02b60444020891f0e6a00243118cbd0aca3e2410c82050e0a028c494892f01da015200bc1d1040e055c36a80170f7604540d8810d0f7a093c751401783a2012c0ac86b9098207dc0bb800d0016011406d820702b207440ab81771bb60bfc0154015801e055c08c80170f761edc01d801500c64284056920513fe1d5c048804f0066056c08881b5197a0624178885b107a051c07d8c56802b003c00a80170f7600ec08c86bf1b761a8c34f805d00fa3bac3f28cbc802b005c3dd8157023200544ff8121194a1a8c02781b1000202d40d180f6802b005c00e87bb0076055c08c812b0d7e0054065812d0d4606c400080ff01ed00763dd803b11a2498a00bc01702ae007c000801d0742274400d401f82ae0074326803b0002043c00d401d80c6275c850401782ae005c03189ff13ae0a5c00f8365036a01c400e8099010626ac01a401d80e2055c03189d709060d443c2820101ea13a44c291d3006a034a00bc01714c202da00bc01d002e1ab4090812b02ae032c2d3811902ae013c0388085004600a40f88041016a0764828402982ae013c08c80690a4a00a409b8041038602d471a80e680473cb46bb8d7300c9007608c812b0d5a048400b811102b6055c065804f00e212243b5808501ee129c3118145036a0584091884d11b63cb46bb859d1ae614940ec856301cd005e356812109121dac08c87c90046004407b81f100b6275c295852504d208b407384170ac62e6c31180170656078200bc119004603dc5e786dd031e3522007c0570256003c6dd8017003a06343dd401d80261eea00bc00f08ae00c486b8bcf0022005c0e8801d22a600b200bc00f08ae00c40088dbb0046055c031818d003500466dd90d7179e008c3e4815721aa005c00e8063094e0e840368011007609a410483d90f2e13a40ec80e68023037402481d90021007600990d7179e046400e80bf05e9005e2e88159002d00c601187c902ae07c4103805b003e00f43dd87bd003602242928071036a0124018403d82ae081c08c801f1aba0214027802301ee435c5e7803b04d200cc3db808f17ca1dac10487eb0ac6444436c805300c2035401e848901d5014e103815702323574027802301ee435c5e7805280c3052c0b28b20807b081c3db876b02ae3574042804f00a600f459085ff014e04ec04d885311ba231c28185c50b39014e026885b107a04ec1c9404d823a0dac60440338e8a26ac3719262803f2f3c011801f015a397499f9204803f2f3c01187bb0f7a275c2c690a1267e120a007c157001e27fc103809d009e0444042841d0bfe029c09d884d10a6427c463801f08c213fc2e281e1031204d4063401f883a081c4ff8119003e00a407b836b01a200cc02681b300a616548e9839e809b081c4ff8029006600ec0ab81b50306261408c80f703e2474c04a839f0d4a23e428280f501fe13a408580e68067081c02d81f10f761ef400d878513ae149447c84a7074203d431081a1006302540734029840e055c000809900f20124062401f831206b48c8822b01ed003e0ab811900c2018c00f8031037a1f1c02581f90242027c04b802901ee01fc35086a30126019c0af8ba9083a00cc0c481b1035a464402e806b213e02fc0a082bb001e227c6c4804d0fca05ec630807b190d00ce09086a30d42028401981c880cf00c4090806102ae018c00f807f0d461a8408c81bd0f8e012c0fc809f012e00a407b8067046e068a033c031024201840ab806300fe1a8c08c81b100ce040c05f806a80cf01840ab80310362018c0258121012e019c57b80e5088a045a033c2bb00ce01fe04587ba80cf1a9412a40298cae055c08c80cd000228dc2508783186600a405b85e5019220dc00e80e5017e0bec033403180c2055c0428119009e044402085ff014e04ec05a885310a2231c46b84ff0b9215ec39a8984803f021408c8031013a013c0888041083a17fc053813b016a2134429883d213e20ec46388a10a0213fc2e285c9028607840c483f100fe007c09880d080ff02ec07e8077036a058403f87d1188501860ab811903a2012c04e804f022204ec426909f0102047c03081d1009602ec20e91cd01aa05dc24d849902cf046405f824b00120db208fc1590bae17540e880ef00960464855802f01a20dac07b408183a2))) (q (ReplayFast.packedGroup 5 0x2692000c001000e055c08c808500160034001841d000a435c027814f1c76059406f8bc4801b071404680728017002c0b181c5011a02140278bd71ba6214c41d807d01f9002e001841d00160034002804f1c762ffa006c7ff0005002e00187ff0085001e0008227038a001c0ab80ce800f00240058009029204645ec800703a6013c08d884d213e0474058800f00263052003c1570dfd000608c801102ae003400381db002a013c65d8c1501f605444268cbd213e04740008148802b055c006800e802300240ab8119010a003400381c503b6013c2ff80a7197603ec4268853213e20ec463800f182a037c0a180f10b8a13fc36180ab004604a47ae400f8012435c058400d8232000c11381c50096013c053800d000a04fc78e400d8012025c0068141236e053400786c3016d003e00486c3003a04bc0ae805e801b000c0028f1c800f003c0038411042e04f40068443009a0084013400f800e435c00a8085001e035c0084015800e0034009c1db21ae00040a4811d001f000c4028c42801b216c41e813b009d000610390d703a2071c24b813300022952003c003088602a420e8007009e1f7c09d8047107a22840a94007800606f402787ff012e01a40ac80a7027633f436c854310a602d443e4003800603e4004811919720024006800700ae03a2003c00f000e079c0018119002e0744004811300ae030c86b86c300262e1a006c00703ce0034027401383a2006c47c852b0a5a0062006c41d0c46004c007800703a217fc09d884d10a2427c46b81e1031206d40b0800d0aca01ba007c00f002704ac009400f800e079c027811900ee007c00381e703a2005c095866500120054653813f001d005600381d10a86005400684450211007e00381e701e5001e0258006801b005c0048cf8800f000c0048149023204ac00380b102ae435c0278057015e0034426909f023a3102006c0a7002e002467c93c101f632fa001c0030012002e0e8849702b2376c0008472800700243618001025600340ec81570016003429580030092007c067801d0012009429285ad24c600da012c11902010076250801c803f055c027800d0006005c004801f1e5202d467c402381563cba00fc0a7002500760de87c70b520362009c00916e9000e0ab80170012044c070850d10261204093804f000634643e886df1e662fec053809116e900360ab8085002e002403481cf009e000406e926d1e5a029c5ba400b82ae005c00580bd0cca0292005c12b00ae04640ab8085002e002400080b70226038424080b1009e02bc003800d0016435c053815501b63bcc0098024802f055c08c8009002e040c65c40178012) (q (ReplayFast.packedGroup 2 0xc0f380048007000402780a7027620f44508009172a00040018007018204f40394009800600041f8800708320eb422390d70295001e00081190012030a002c1190002002402580ae8003000c0958005000204640058b4b0ffe2de401090d701f22ce406f807507760fac0f280068017002408240078436) (ReplayFast.packedGroup 0 0xae000408c8b9b0002000c0958b208007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37422 : (runProg 6 (evenMask 217) (s37422,get4 s37422 0) p37422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h76 h80 h92 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3274 64),Z7606,(R u1 Z5 1)⟩,⟨(R u80 Z818 80),Z4410,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6472,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z172 76),Z3538,(R (R Z7820 u44 44) u108 108),(R u76 Z172 76)⟩,⟨(R u29 Z1051 29),(R (R Z4659 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,(R (R Z5676 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6713,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,Z4863,Z1193,Z1193⟩,⟨Z1947,Z5854,Z1947,Z1947⟩,⟨Z2785,(R (R Z6925 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z499 76),Z4146,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨Z2161,Z6096,Z2161,Z2161⟩,⟨Z3032,(R (R Z7274 u44 44) u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,(R (R Z7660 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z901,Z4463,Z901,Z901⟩,⟨(R u29 Z1564 29),Z5548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z6512 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z249,Z3615,Z249,Z249⟩,⟨Z1113,Z4701,Z1113,Z1113⟩,⟨(R u103 Z1808 103),Z5732,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3878,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1213 20),(R (R Z5069 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1975,Z5956,Z1975,Z1975⟩,⟨Z2893,(R Z6987 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z546 76),Z4194,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1411 u92 92),(R (R Z5273 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2212 u44 44),(R Z6190 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3054,(R (R Z7377 u44 44) u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u65 Z66 65)⟩,⟨Z980,Z4510,Z980,Z980⟩,⟨Z1604,(R (R Z5581 u56 56) u120 120),Z1604,Z1604⟩,⟨(R (R Z2482 u108 108) u128 128),Z6556,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z290,Z3661,Z290,Z290⟩,⟨Z1137,Z4723,Z1137,Z1137⟩,⟨Z1847,(R (R Z5757 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2678 u84 84),Z6823,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z395,Z3996,Z395,Z395⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2029 103),(R (R Z6002 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2965,Z7095,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4250,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5422,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z6402,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7510,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R (R Z7769 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z998 20),Z4553,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6616,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3724,Z314,Z314⟩,⟨Z1167,Z4814,Z1167,Z1167⟩,⟨(R Z1894 u39 39),(R (R Z5803 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2755 u56 56),Z6858,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4033 u56 56) u120 120),Z459,Z459⟩,⟨Z1328,Z5163,Z1328,Z1328⟩,⟨(R Z2082 u120 120),Z6056,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2994,(R (R Z7156 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z747 u16 16),Z4358,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),Z5474,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7558,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3283 64),(R (R Z7616 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u80 Z823 80),Z4418,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6480,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3566,(R (R Z7828 u44 44) u108 108),(R u76 Z185 76)⟩,⟨(R u93 Z1077 93),Z4670,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6723,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3816,Z356,Z356⟩,⟨Z1197,(R (R Z4885 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1953,(R (R Z5858 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2805,(R (R Z6952 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,⟨Z1381,Z5234,Z1381,Z1381⟩,⟨Z2179,Z6122,Z2179,Z2179⟩,⟨Z3037,Z7311,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R Z7670 u44 44) u108 108),Z35⟩,⟨Z928,Z4478,Z928,Z928⟩,⟨(R u29 Z1568 29),Z5556,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6528 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z263,Z3620,Z263,Z263⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z3882,Z382,Z382⟩,⟨Z1230,Z5096,Z1230,Z1230⟩,⟨(R u103 Z2008 103),Z5978,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2927 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4210,Z557,Z557⟩,⟨Z1417,(R (R Z5294 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2230,(R (R Z6266 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u64 Z3063 64),Z7489,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,Z7733,(R u65 Z70 65)⟩,⟨(R Z984 u84 84),Z4526,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1640 80),Z5591,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2501 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z294,Z3674,Z294,Z294⟩,⟨Z1143,(R (R Z4764 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1854,Z5780,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z6831 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z399 80),Z4003,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1293 93),Z5143,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z6008,Z2045,Z2045⟩,⟨Z2978,(R Z7107 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),Z4316,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R Z6408 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7519 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R (R Z7777 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u20 Z1002 20),Z4593,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1734,Z5644,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3756,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,Z4823,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5811 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2760 u56 56),(R (R Z6866 u44 44) u108 108),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z476,Z4038,Z476,Z476⟩,⟨Z1342,Z5178,Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z6064,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2998,(R Z7216 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z758 80),Z4366,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1499 93),Z5478,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z6450 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3254,Z7572,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R (R (R Z7636 u44 44) u92 92) u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4434,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z6498 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R (R Z4679 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1788 u39 39),Z5700,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6734,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨Z1201,(R (R Z4894 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1966,(R (R Z5865 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u103 Z2827 103),(R Z6960 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4173 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1401,Z5244,Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z6136,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R (R Z7325 u44 44) u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,Z7685,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4496,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5569,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨Z1124,(R (R Z4711 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1824,(R (R Z5743 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R Z6807 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3887,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5101,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2013 103),(R Z5986 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2939 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4232,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u20 Z1424 20),(R (R Z5303 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2236 u108 108),(R Z6358 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,(R (R Z7494 u44 44) u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R (R Z7741 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u20 Z990 20),Z4536,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3691,Z298,Z298⟩,⟨Z1147,Z4783,Z1147,Z1147⟩,⟨Z1863,(R (R Z5784 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6840,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1309,Z5148,Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z6016,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2985,(R Z7120 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z708 80),Z4333,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1487 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),Z7528,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R (R Z7797 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u20 Z1006 20),(R (R Z4607 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1749,(R (R Z5648 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3762,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1177,Z4831,Z1177,Z1177⟩,⟨Z1930,(R (R Z5843 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2777,Z6893,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u12 12),Z4043,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1355 u92 92),Z5185,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2133,Z6072,Z2133,Z2133⟩,⟨Z3009,(R Z7238 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z805 80),Z4375,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1503 29),Z5493,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6456,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7581 u44 44) u92 92) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R Z7640 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4455 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5540,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R Z4695 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u103 Z1797 103),(R (R Z5704 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),Z6740,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨(R u20 Z1206 20),Z4901,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1971,(R (R Z5869 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2831,(R (R Z6975 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z542 76),Z4179,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1407 u92 92),Z5263,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨Z3047,(R (R (R Z7346 u44 44) u92 92) u108 108),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,(R (R (R Z7705 u44 44) u92 92) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z942 20),Z4502,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1592 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩⟩,⟨⟨Z286,Z3645,Z286,Z286⟩,⟨Z1133,(R (R Z4716 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1831,(R (R Z5747 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2668,Z6813,Z2668,Z2668⟩⟩,⟨⟨Z391,Z3984,Z391,Z391⟩,⟨Z1254,(R (R Z5111 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2025 103),Z5994,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2952,Z7083,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4239 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7505 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R (R Z7749 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u20 Z994 20),(R (R Z4540 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6606,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z303,Z3715,Z303,Z303⟩,⟨Z1155,Z4804,Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z5797,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z6848,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R u103 Z2065 103),Z6046,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2989,(R (R Z7138 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z722,Z4350,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5462,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3205 u128 128),(R (R Z7547 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3530,(R (R Z7801 u44 44) u108 108),(R u20 Z147 20)⟩,⟨(R u20 Z1012 20),Z4618,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1755,(R (R Z5659 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,(R (R Z4845 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1940,(R (R Z5847 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z6906 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,⟨(R Z1359 u92 92),(R (R Z5189 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z3028,(R (R Z7258 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z811 80),Z4402,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1507 29),Z5502,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6464,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3267 64),(R Z7586 u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3276 64),(R (R Z7612 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4411,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6474,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3540,(R (R Z7821 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R u29 Z1057 29),(R (R Z4660 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,(R (R Z5689 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6718,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨Z1194,(R (R Z4864 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1948,Z5855,Z1948,Z1948⟩,⟨(R Z2786 u120 120),Z6946,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4147,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨Z2170,Z6114,Z2170,Z2170⟩,⟨Z3033,(R (R Z7275 u44 44) u108 108),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z7661,(R u65 Z31 65)⟩,⟨Z908,Z4466,Z908,Z908⟩,⟨(R u29 Z1565 29),Z5552,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z6514 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z255,Z3616,Z255,Z255⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z5733,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3879,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1215,Z5071,Z1215,Z1215⟩,⟨Z1976,Z5958,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z6988 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z547 76),Z4198,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1412,(R (R Z5281 u56 56) u120 120),Z1412,Z1412⟩,⟨(R Z2214 u44 44),(R (R Z6206 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3057 64),(R (R Z7379 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u65 Z67 65)⟩,⟨Z981,Z4511,Z981,Z981⟩,⟨Z1606,(R (R Z5582 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6564,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3665,Z291,Z291⟩,⟨Z1139,Z4730,Z1139,Z1139⟩,⟨Z1848,(R (R Z5770 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2679 u84 84) u120 120),Z6824,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z3998,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1286 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R (R Z6003 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2973,(R Z7096 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4251,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6404,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,Z7770,(R u65 Z116 65)⟩,⟨(R u20 Z999 20),Z4556,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1723,Z5638,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6620,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z317,Z3733,Z317,Z317⟩,⟨Z1169,Z4815,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5807 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2757 u56 56),(R (R Z6863 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z465,(R (R Z4034 u56 56) u120 120),Z465,Z465⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨Z2083,(R Z6057 u92 92),Z2083,Z2083⟩,⟨Z2995,(R Z7204 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z748 u16 16),Z4359,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6434,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7567 u92 92),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R Z3286 u56 56) 64),Z7630,(R u65 Z19 65)⟩,⟨(R u80 Z827 80),Z4419,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1532 93),Z5529,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6488,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3572,(R (R Z7830 u44 44) u108 108),(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),Z4674,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,(R (R Z5694 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u113 Z2558 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3817,Z357,Z357⟩,⟨Z1198,Z4886,Z1198,Z1198⟩,⟨Z1956,(R (R Z5859 u56 56) u120 120),Z1956,Z1956⟩,⟨(R (R Z2808 u39 39) u56 56),Z6953,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z524,Z4170,Z524,Z524⟩,⟨Z1382,Z5235,Z1382,Z1382⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨Z3038,(R (R Z7313 u44 44) u108 108),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7671 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),Z4486,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z5558,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3632,Z267,Z267⟩,⟨Z1119,Z4708,Z1119,Z1119⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3884,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1235,Z5097,Z1235,Z1235⟩,⟨(R u103 Z2009 103),Z5980,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2928 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,Z4218,Z564,Z564⟩,⟨(R u20 Z1418 20),Z5297,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2231,(R (R Z6268 u44 44) u108 108),Z2231,Z2231⟩,⟨(R u64 Z3065 64),(R Z7490 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R (R Z7734 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),Z4530,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1646 80),Z5593,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3675,Z295,Z295⟩,⟨Z1144,Z4765,Z1144,Z1144⟩,⟨Z1856,Z5781,Z1856,Z1856⟩,⟨(R u49 Z2693 49),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,⟨(R u93 Z1299 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,Z6010,Z2048,Z2048⟩,⟨Z2979,Z7110,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4318,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2307 45),Z6410,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7520 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R (R Z7778 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u20 Z1003 20),Z4594,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨Z2522,(R (R Z6636 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z332,Z3758,Z332,Z332⟩,⟨Z1173,Z4824,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5812 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,(R (R Z6867 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,⟨Z1343,(R (R Z5179 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z7217,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z760 80),Z4367,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1500,Z5480,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z6451 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3255,Z7573,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R Z7637 u92 92),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5537,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R Z6500 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R (R Z4680 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6735,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z365,Z3833,Z365,Z365⟩,⟨(R u20 Z1202 20),(R (R Z4898 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1967,Z5866,Z1967,Z1967⟩,⟨Z2828,(R (R Z6964 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4174 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z7332 u92 92),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u1 Z42 1)⟩,⟨Z934,(R (R Z4498 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1583 93),Z5572,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6543 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z281,Z3639,Z281,Z281⟩,⟨Z1125,(R (R Z4712 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1825,Z5744,Z1825,Z1825⟩,⟨Z2628,Z6810,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z388 80),Z3946,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1251 u120 120),Z5104,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2015 103),(R Z5988 u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2942,(R (R Z7019 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4234,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1426,Z5304,Z1426,Z1426⟩,⟨(R Z2237 u108 108),Z6362,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7495,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,Z7742,(R u1 Z92 1)⟩,⟨(R u20 Z991 20),(R (R Z4537 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5604 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z299,Z3707,Z299,Z299⟩,⟨Z1148,Z4799,Z1148,Z1148⟩,⟨(R Z1865 u108 108),(R (R Z5785 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z4016,Z429,Z429⟩,⟨Z1310,(R (R Z5153 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u103 Z2060 103),Z6030,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2986,(R (R (R Z7121 u44 44) u92 92) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z711 80),Z4334,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R Z7532 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,(R (R Z7798 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u20 Z1007 20),(R (R Z4608 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1750,(R (R Z5649 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3763,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1178,(R (R Z4834 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1934,Z5844,Z1934,Z1934⟩,⟨Z2778,(R (R Z6894 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z486 76),Z4046,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1356 u92 92),Z5186,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2136,(R (R Z6074 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3011,(R (R (R Z7241 u44 44) u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4378,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6458,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3261 u128 128),(R Z7582 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R Z7641 u92 92),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4456 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1555 29),Z5541,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6507 u44 44) u92 92) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,(R (R Z4696 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u103 Z1798 103),(R (R Z5713 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3868,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1207 20),Z5060,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1972,(R (R Z5870 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u103 Z2832 103),(R Z6984 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4183,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1408 u92 92),(R (R Z5264 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨Z3049,(R (R Z7355 u44 44) u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R Z7706 u92 92),(R u65 Z63 65)⟩,⟨Z954,Z4503,Z954,Z954⟩,⟨(R u93 Z1593 93),Z5578,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6550,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z287,Z3647,Z287,Z287⟩,⟨Z1134,(R (R Z4718 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1834,(R (R Z5748 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2675 u120 120),(R Z6818 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z392,Z3990,Z392,Z392⟩,⟨(R u29 Z1255 29),Z5118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2026 103),Z5996,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2958,(R Z7084 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4240 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6378,Z2241,Z2241⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7506,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R (R Z7750 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u20 Z995 20),Z4547,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5613 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z305,Z3716,Z305,Z305⟩,⟨Z1158,(R (R Z4809 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z1869 u108 108),(R (R Z5798 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,(R (R Z6849 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5160,Z1322,Z1322⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨Z2990,(R (R Z7145 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z724,(R (R Z4354 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1492 93),Z5464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3206 u128 128),(R (R Z7548 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3531,Z7803,(R u20 Z153 20)⟩,⟨(R u20 Z1015 20),Z4654,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨Z1182,Z4846,Z1182,Z1182⟩,⟨Z1943,(R (R Z5848 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R (R Z6910 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4134,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R Z2157 u44 44),Z6080,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3029,(R (R Z7265 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4404,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3268 64),(R (R Z7590 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3277 64),(R (R Z7613 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4414,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1529 93),Z5526,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6476,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3542,(R (R Z7823 u44 44) u108 108),(R u76 Z178 76)⟩,⟨(R u93 Z1070 93),Z4663,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5690,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6719,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨Z1195,(R (R Z4872 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1950,Z5856,Z1950,Z1950⟩,⟨Z2787,Z6947,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z501 76),Z4154,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1374,(R (R Z5231 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨Z3034,(R (R Z7276 u44 44) u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7667 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z926,Z4470,Z926,Z926⟩,⟨(R u29 Z1566 29),Z5554,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6516 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z261,Z3617,Z261,Z261⟩,⟨Z1116,Z4703,Z1116,Z1116⟩,⟨(R u103 Z1810 103),(R (R Z5734 u56 56) u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),Z6794,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨(R u20 Z1218 20),Z5091,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2004 103),Z5960,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2916,(R Z6989 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z548 76),Z4202,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1414,Z5282,Z1414,Z1414⟩,⟨Z2215,(R (R Z6208 u44 44) u108 108),Z2215,Z2215⟩,⟨(R u64 Z3059 64),(R (R Z7380 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u65 Z68 65)⟩,⟨Z982,Z4514,Z982,Z982⟩,⟨(R u64 Z1624 64),(R (R Z5583 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z292,Z3671,Z292,Z292⟩,⟨Z1140,Z4731,Z1140,Z1140⟩,⟨Z1850,(R (R Z5775 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2680 u84 84) u120 120),Z6825,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4000,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1287 93),Z5139,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R (R Z6004 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2975,(R (R Z7100 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u29 Z1476 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R Z6405 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7516 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z7771,(R u65 Z117 65)⟩,⟨(R u20 Z1000 20),(R (R Z4575 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1730,(R (R Z5639 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2518 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3735,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1170,Z4817,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z5808,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2758 u56 56),(R (R Z6864 u44 44) u108 108),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z466,(R (R Z4035 u56 56) u120 120),Z466,Z466⟩,⟨Z1330,(R (R Z5174 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z6058 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2996,(R (R Z7208 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z750,Z4362,Z750,Z750⟩,⟨(R u93 Z1497 93),Z5476,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6436,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3216 64),Z7570,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R Z7634 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4422,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5531,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z6494 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3575,Z7849,Z194⟩,⟨(R u93 Z1083 93),Z4676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R (R Z5698 u56 56) u120 120),Z1774,Z1774⟩,⟨Z2574,Z6726,Z2574,Z2574⟩⟩,⟨⟨Z359,Z3818,Z359,Z359⟩,⟨Z1199,Z4887,Z1199,Z1199⟩,⟨Z1962,(R (R Z5863 u56 56) u120 120),Z1962,Z1962⟩,⟨(R (R Z2810 u39 39) u56 56),Z6956,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z529,Z4171,Z529,Z529⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨Z2182,(R Z6126 u92 92),Z2182,Z2182⟩,⟨Z3041,Z7314,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7674,(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4490,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5567,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨Z1121,(R (R Z4709 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1821,(R (R Z5739 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6801,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,Z3885,Z385,Z385⟩,⟨Z1241,(R (R Z5098 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u103 Z2010 103),Z5982,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2933 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4226,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1420,(R (R Z5299 u56 56) u120 120),Z1420,Z1420⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨Z3067,Z7491,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z87,Z3451,Z7735,Z87⟩,⟨(R Z986 u84 84),Z4533,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5594 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3689,Z296,Z296⟩,⟨Z1145,Z4767,Z1145,Z1145⟩,⟨Z1857,Z5782,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z6833 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,⟨Z1304,Z5145,Z1304,Z1304⟩,⟨(R (R Z2053 u39 39) u56 56),Z6012,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2983,(R (R Z7111 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z695 u16 16),Z4322,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7524 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R (R Z7779 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u20 Z1004 20),Z4602,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1736,Z5646,Z1736,Z1736⟩,⟨(R u49 Z2523 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3759,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1174,Z4825,Z1174,Z1174⟩,⟨Z1924,(R (R Z5813 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2769,Z6869,Z2769,Z2769⟩⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,⟨Z1353,(R (R Z5183 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3005,(R (R Z7220 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z776,Z4370,Z776,Z776⟩,⟨(R u29 Z1501 29),Z5489,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z6452 u92 92),Z2329,Z2329⟩,⟨(R Z3258 u128 128),Z7576,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z7638 u92 92),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1552,(R (R Z5538 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2365 109),(R Z6502 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,(R (R Z4693 u56 56) u120 120),Z1098,Z1098⟩,⟨(R Z1791 u39 39),(R (R Z5702 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6736,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1203,(R (R Z4899 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1968,Z5867,Z1968,Z1968⟩,⟨(R u103 Z2829 103),(R Z6971 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4175 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1404,(R (R Z5254 u56 56) u120 120),Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3045,(R (R Z7336 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R Z7694 u92 92),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4499 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6544 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z283,Z3642,Z283,Z283⟩,⟨Z1131,(R (R Z4714 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1828,Z5745,Z1828,Z1828⟩,⟨(R Z2649 u56 56),(R (R Z6811 u44 44) u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z389,(R (R Z3958 u56 56) u120 120),Z389,Z389⟩,⟨(R (R Z1252 u84 84) u120 120),Z5108,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2022 103),Z5990,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,(R (R Z7020 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4236,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u20 Z1428 20),Z5305,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R Z2238 u108 108),Z6366,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7496,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z7743,(R u1 Z99 1)⟩,⟨(R u20 Z992 20),(R (R Z4538 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5605,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6603 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1149,Z4800,Z1149,Z1149⟩,⟨(R Z1866 u108 108),Z5786,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),Z6843,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5156,Z1315,Z1315⟩,⟨(R u103 Z2061 103),Z6034,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2987,(R Z7122 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z712 80),Z4336,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,(R (R Z7539 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z139,Z3527,(R (R Z7799 u44 44) u108 108),Z139⟩,⟨(R u20 Z1008 20),Z4611,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1751,Z5656,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6654,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1179,Z4835,Z1179,Z1179⟩,⟨Z1936,Z5845,Z1936,Z1936⟩,⟨Z2779,Z6903,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z488 76),Z4047,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1357 u92 92),(R (R Z5187 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2144,(R (R Z6075 u44 44) u108 108),Z2144,Z2144⟩,⟨Z3018,(R Z7242 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4386,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6460,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,(R Z7583 u92 92),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R (R Z7645 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z894 20),Z4459,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3613,Z244,Z244⟩,⟨Z1108,Z4698,Z1108,Z1108⟩,⟨Z1799,Z5718,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6742,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3874,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1209,Z5064,Z1209,Z1209⟩,⟨Z1973,(R (R Z5871 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u103 Z2833 103),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z544 76),Z4186,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1409 u92 92),Z5267,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2210 u44 44),Z6156,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3051,(R (R Z7363 u44 44) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,(R Z7707 u92 92),(R u65 Z64 65)⟩,⟨Z962,Z4506,Z962,Z962⟩,⟨(R u93 Z1594 93),Z5579,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),Z6552,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨Z1135,(R (R Z4719 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1837,(R (R Z5749 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u120 120),Z6821,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z393 80),Z3992,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1260 29),Z5122,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2027 103),Z5998,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2959,(R (R Z7088 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4246,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6382,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7507,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R (R Z7751 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u20 Z996 20),Z4550,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5621 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6610,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z306,Z3718,Z306,Z306⟩,⟨Z1160,Z4810,Z1160,Z1160⟩,⟨(R Z1870 u108 108),Z5799,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2753,(R (R Z6856 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z452 65),Z4031,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R (R Z5161 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2069,Z6052,Z2069,Z2069⟩,⟨Z2991,(R (R Z7152 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4355 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u128 128),(R (R Z7549 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3533,(R (R Z7818 u44 44) u108 108),(R u20 Z160 20)⟩,⟨Z1042,Z4656,Z1042,Z1042⟩,⟨Z1757,Z5662,Z1757,Z1757⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3794,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1183,Z4848,Z1183,Z1183⟩,⟨Z1945,(R (R Z5849 u56 56) u120 120),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6918,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4138,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1362,(R (R Z5218 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z6082,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3030,(R (R Z7272 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3270 64),(R (R Z7598 u44 44) u108 108),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3280 64),(R (R Z7615 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4415,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6478,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3564,(R (R Z7824 u44 44) u108 108),(R u76 Z182 76)⟩,⟨(R u93 Z1076 93),Z4667,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5692,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z6720 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1196,Z4873,Z1196,Z1196⟩,⟨Z1951,(R (R Z5857 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2802,(R Z6948 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z510,Z4155,Z510,Z510⟩,⟨Z1380,Z5232,Z1380,Z1380⟩,⟨Z2172,Z6120,Z2172,Z2172⟩,⟨Z3035,Z7310,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R Z7668 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z927,Z4471,Z927,Z927⟩,⟨(R u29 Z1567 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6518 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z262,Z3618,Z262,Z262⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨Z1815,Z5735,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z6795 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3881,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1229,Z5093,Z1229,Z1229⟩,⟨(R u103 Z2006 103),Z5974,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2921 113),(R Z6990 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4206,Z554,Z554⟩,⟨(R u20 Z1415 20),Z5293,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,Z6210,Z2229,Z2229⟩,⟨Z3061,(R (R Z7381 u44 44) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),Z4518,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1627 u16 16),Z5586,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2498 49),(R (R Z6575 u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨Z1142,Z4755,Z1142,Z1142⟩,⟨Z1851,(R (R Z5779 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2681,Z6826,Z2681,Z2681⟩⟩,⟨⟨Z398,Z4002,Z398,Z398⟩,⟨(R u93 Z1292 93),Z5141,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨Z2976,Z7101,Z2976,Z2976⟩⟩,⟨⟨(R Z692 u16 16),Z4314,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),Z5430,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R Z6406 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7517 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R (R Z7776 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z1001 20),(R (R Z4576 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1733,(R (R Z5643 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z3741,Z329,Z329⟩,⟨Z1171,(R (R Z4822 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u109 Z1906 109),Z5810,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,(R (R Z6865 u44 44) u108 108),Z2759,Z2759⟩⟩,⟨⟨Z469,(R (R Z4036 u56 56) u120 120),Z469,Z469⟩,⟨Z1332,Z5176,Z1332,Z1332⟩,⟨(R u109 Z2110 109),Z6062,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,Z7210,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),Z4363,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1498 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z6449 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R (R Z7571 u44 44) u108 108),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R Z7635 u92 92),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5533,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R Z6496 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3577,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R (R Z4678 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z5699,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6729,Z2575,Z2575⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨Z1200,(R (R Z4890 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1963,(R (R Z5864 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2812 u39 39) u56 56),Z6959,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z531,Z4172,Z531,Z531⟩,⟨Z1386,(R (R Z5243 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z6130,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,Z7320,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7675,(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4494,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z6538,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨Z1122,(R (R Z4710 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6806,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨(R (R Z1249 u84 84) u120 120),Z5099,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2011 103),Z5984,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2934 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4228,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u20 Z1422 20),Z5302,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨(R u64 Z3070 64),Z7492,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z88,Z3452,Z7738,Z88⟩,⟨Z988,Z4534,Z988,Z988⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3690,Z297,Z297⟩,⟨Z1146,(R (R Z4780 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1860,(R (R Z5783 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z6834 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z6014,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2984,Z7112,Z2984,Z2984⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6414,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,(R (R Z7780 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u20 Z1005 20),(R (R Z4606 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1737,(R (R Z5647 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1175,Z4829,Z1175,Z1175⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨Z2770,Z6889,Z2770,Z2770⟩⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,⟨(R Z1354 u92 92),Z5184,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3006,(R (R Z7231 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4374,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6454,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3259 u128 128),(R Z7580 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R Z7639 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4454 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5539,Z1553,Z1553⟩,⟨Z2381,(R Z6504 u92 92),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R (R Z4694 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u103 Z1796 103),(R (R Z5703 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),(R Z6737 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨Z1204,(R (R Z4900 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1969,Z5868,Z1969,Z1969⟩,⟨(R u103 Z2830 103),Z6974,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4176 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1406,Z5255,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6148,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3046,Z7341,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R (R (R Z7698 u44 44) u92 92) u108 108),(R u1 Z45 1)⟩,⟨(R u20 Z941 20),(R (R Z4500 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),Z5576,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z6546,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,⟨Z1132,(R (R Z4715 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨Z2662,Z6812,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z390 80),Z3978,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5110,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2024 103),Z5992,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2947,Z7082,Z2947,Z2947⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4238 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1431 20),Z5306,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R Z2239 u108 108),Z6368,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7501 u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R (R Z7748 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u20 Z993 20),(R (R Z4539 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨Z1154,Z4802,Z1154,Z1154⟩,⟨Z1867,Z5787,Z1867,Z1867⟩,⟨Z2731,Z6845,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z4024,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨(R u103 Z2063 103),Z6035,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2988,(R (R Z7130 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z714,Z4342,Z714,Z714⟩,⟨(R u93 Z1490 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,(R (R Z7546 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3528,(R (R Z7800 u44 44) u108 108),Z141⟩,⟨(R u20 Z1009 20),Z4615,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3767,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,Z4836,Z1180,Z1180⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨Z2780,Z6905,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z489 76),Z4122,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,(R (R Z5188 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2145,(R (R Z6076 u44 44) u108 108),Z2145,Z2145⟩,⟨Z3026,(R (R Z7250 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4394,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1506 29),Z5501,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6462,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3265 64),(R Z7585 u92 92),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,(R (R Z7653 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z900,Z4462,Z900,Z900⟩,⟨(R u29 Z1557 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),(R Z6510 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1111,Z4700,Z1111,Z1111⟩,⟨Z1800,(R (R Z5721 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6759,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1212 20),Z5068,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R Z2835 u120 120),(R Z6986 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z545 76),Z4187,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1410 u92 92),Z5272,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2211 u44 44),Z6158,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3052,Z7375,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u65 Z65 65)⟩,⟨Z979,Z4507,Z979,Z979⟩,⟨(R u93 Z1595 93),Z5580,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2476 80),Z6554,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨Z1136,(R (R Z4720 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1845,Z5750,Z1845,Z1845⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6822 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z394 80),Z3994,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1261 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2028 103),Z6000,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2962,Z7089,Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4247,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5420,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7508,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R (R Z7752 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u20 Z997 20),Z4551,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5634 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3719,Z308,Z308⟩,⟨Z1164,Z4812,Z1164,Z1164⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨Z2754,Z6857,Z2754,Z2754⟩⟩,⟨⟨Z455,Z4032,Z455,Z455⟩,⟨Z1327,Z5162,Z1327,Z1327⟩,⟨Z2071,Z6054,Z2071,Z2071⟩,⟨Z2993,(R (R Z7154 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4356 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),Z5472,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3208 u128 128),(R (R Z7550 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3536,(R (R Z7819 u44 44) u108 108),(R Z163 u12 12)⟩,⟨(R u29 Z1044 29),(R (R Z4658 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,(R (R Z5668 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3795,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1184,(R (R Z4855 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1946,(R (R Z5853 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2784 u120 120),(R Z6921 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4142,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R Z2159 u44 44),Z6084,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3031,(R (R Z7273 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6470,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3271 64),(R (R Z7605 u44 44) u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37422 ok37422)
