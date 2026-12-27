import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s17282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144009971319816220) (lf 57349) (lf 57349)) (node (lf 8781505959783715651750) (lf 1071947981182058534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241820749) (lf 3473693)) (node (node (lf 13490004101) (lf 1144030862041055262) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 7231799294908138962958) (lf 2056381) (lf 2056381)) (lf 1908967) (lf 3211625)) (node (node (lf 10256777044238822162438) (lf 900815589428756526) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 48933703852041) (lf 7674638258362913259556) (lf 48933703852041) (lf 48933703852041)) (lf 9224480056519836713138) (lf 94564442988588)) (node (node (lf 127555161342116) (lf 1135043453861691488) (lf 127555161342116) (lf 127555161342116)) (lf 16309215443) (lf 1024123) (lf 1116988373152940048))) (node (node (node (lf 1089541) (lf 1135019264605519900) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 129752774836312) (lf 16308936883) (lf 16308936883)) (lf 1827031) (lf 3260711)) (node (node (lf 112711552835723) (lf 9371729710346070769708) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548461) (lf 9002758783581515202574) (lf 1548461) (lf 1548461)) (lf 15906726059) (lf 3391869)) (node (node (lf 10478020865789331144716) (lf 9371909855430677545006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1925323) (lf 9002947947960004640806) (lf 1925323) (lf 1925323)) (lf 136905641074869) (lf 1144013272338382900)) (node (node (lf 1417261) (lf 1044920334828765192) (lf 1417261) (lf 1417261)) (lf 1098999269653364884) (lf 8523800687) (lf 1117002666804314128))) (node (node (node (lf 11074117765) (lf 810742494416699422) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574676) (lf 9076861008551869251592) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1990887) (lf 3211577)) (node (node (lf 9346855575561) (lf 918828888426643500) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 8560172033800502018062) (lf 17114325175) (lf 17114325175)) (lf 1135037413930401964) (lf 109962102112272)) (node (node (lf 1351717) (lf 7822320307239519846454) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 1107999865461932088) (lf 130305886822541) (lf 130305886822541)) (lf 140204444672243) (lf 109955994845200)) (node (node (lf 130303739076749) (lf 698140415144149006) (lf 130303739076749) (lf 130303739076749)) (lf 66526963769431) (lf 3162371) (lf 1144031961552699408))) (node (node (node (lf 10134610055) (lf 963869282075574302) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974220161190) (lf 1044912086343680012) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16443580645) (lf 3457357)) (node (node (lf 12013723795) (lf 9372080991117006307372) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878649892996) (lf 8781587009179482718228) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 909417) (lf 139648916504604)) (node (node (lf 10847144907794593103878) (lf 9371909871923351961676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1712209) (lf 9372058511608756486326) (lf 783720896249823248)) (node (node (lf 61026049777679) (lf 747682760227078164) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 3293449) (lf 138546786844700)))) (node (node (node (node (lf 548871) (lf 1116991671687872540) (lf 548871) (lf 548871)) (node (lf 26941189365777) (lf 1130517867491098672) (lf 26941189365777) (lf 26941189365777)) (lf 8389369885) (lf 3408159)) (node (node (lf 9597722763) (lf 136347495694366) (lf 9597722763) (lf 9597722763)) (node (lf 2056383) (lf 8781325797102559870990) (lf 2056383) (lf 2056383)) (lf 2023655) (lf 3285391)) (node (node (lf 963870385950048390) (lf 7896125293534955274286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638012101) (lf 936838888352776228) (lf 15638012101) (lf 15638012101)) (lf 68727329300533) (lf 810743601377476654)) (node (node (lf 127555161325704) (lf 85222084272148) (lf 127555161325704) (lf 127555161325704)) (lf 64327403610181) (lf 2089211) (lf 98962489376784))) (node (node (node (lf 4630585349) (lf 1144030862041055260) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579221) (lf 1099008061853302892) (lf 31339638579221) (lf 31339638579221)) (lf 6510288977) (lf 3375405)) (node (node (lf 112161729912970) (lf 7896017206044386557996) (lf 112161729912970) (lf 112161729912970)) (node (lf 16980091053) (lf 7674638246268285353998) (lf 16980091053) (lf 16980091053)) (lf 8389500973) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 9298276001523035996206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388872717) (lf 1062946276330897456) (lf 44535388872717) (lf 44535388872717)) (lf 9298276040563618513076) (lf 1144014371850010678)) (node (node (lf 59926672416781) (lf 1107970729612066824) (lf 59926672416781) (lf 59926672416781)) (lf 12618104422856315822162) (lf 1148555359906676926) (lf 963882476215304208))) (node (node (node (lf 13221798021) (lf 94564442800158) (lf 13221798021) (lf 13221798021)) (node (lf 31339772796967) (lf 6493920523659648335884) (lf 31339772796967) (lf 31339772796967)) (lf 1990819) (lf 3391803)) (node (node (lf 44531361898505) (lf 7896161321232462676012) (lf 44531361898505) (lf 44531361898505)) (node (lf 565315) (lf 8707800029585975410702) (lf 565315) (lf 565315)) (lf 8523735143) (lf 138549404860432)) (node (node (lf 10773348923200854310916) (lf 9372080996614564446262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 1044949469739286608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204444672215) (lf 136347495137296)) (node (node (lf 8707709976289488486540) (lf 1130494775464869902) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12691900403601495457864) (lf 3252619) (lf 1135043453861691408))) (node (node (node (lf 1368199) (lf 1144013269854748702) (lf 1368199) (lf 1368199)) (node (lf 66524279136309) (lf 936825694213242892) (lf 66524279136309) (lf 66524279136309)) (lf 15906676933) (lf 3424599)) (node (node (lf 29139004465171) (lf 810743596881182766) (lf 29139004465171) (lf 29139004465171)) (node (lf 1646727) (lf 7674593214670058078230) (lf 1646727) (lf 1646727)) (lf 909361) (lf 100066497314846)) (node (node (lf 8486322024707295297670) (lf 9298276018015710412876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436448785) (lf 66528440164409) (lf 954857684640038928)) (node (node (lf 91277957943850287122169870) (lf 1062934734143586324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1827027) (lf 3162383) (lf 900814488306286620)))) (node (node (node (node (lf 1335429) (lf 954873077803057180) (lf 1335429) (lf 1335429)) (node (lf 1369121227842879504) (lf 107762541953080) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 138553297895628) (lf 3178789)) (node (node (lf 1155085) (lf 1144050653250650142) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 6494001589552452780046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 13282196222757368004680) (lf 3506547)) (node (node (lf 1220745) (lf 7896161322331974303790) (lf 1220745) (lf 1220745)) (node (lf 15638012041) (lf 7674638259462424887334) (lf 15638012041) (lf 15638012041)) (lf 136905641320629) (lf 95663954444323)) (node (node (lf 3154468875) (lf 698140414741495816) (lf 3154468875) (lf 3154468875)) (lf 102762089264516544363790356) (lf 8389566573) (lf 900819985864507408))) (node (node (node (lf 2483200005) (lf 1144031961552699420) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 1130538762238869612) (lf 64325255864341) (lf 64325255864341)) (lf 827427) (lf 3359023)) (node (node (lf 17043571204107) (lf 9371756731943835041836) (lf 17043571204107) (lf 17043571204107)) (node (lf 8523341879) (lf 8781442890692871716878) (lf 8523341879) (lf 8523341879)) (lf 130307900154029) (lf 10938974224)) (node (node (lf 10551960982613777399822) (lf 918833286473154612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947084) (lf 8707800048277673082928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827109511223) (lf 138549404860512)) (node (node (lf 90673421238059478307651620) (lf 747682759690207244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430134423) (lf 8523849825) (lf 1144026463994478608))) (node (node (node (lf 1543577607) (lf 810743593928343582) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 8707601870102859120652) (lf 30239992635415) (lf 30239992635415)) (lf 7047258181) (lf 3350935)) (node (node (lf 44533509398541) (lf 963864884700430380) (lf 44533509398541) (lf 44533509398541)) (node (lf 46734412128261) (lf 1107963581578280974) (lf 46734412128261) (lf 46734412128261)) (lf 16040943791) (lf 95668450738204)) (node (node (lf 12148056197) (lf 1144024264971386952) (lf 12148056197) (lf 12148056197)) (node (lf 1712271) (lf 9076843033735778336848) (lf 1712271) (lf 1712271)) (lf 136905775308983) (lf 95660598870032)) (node (node (lf 26941189349391) (lf 882790748645785614) (lf 26941189349391) (lf 26941189349391)) (lf 761931) (lf 3350935) (lf 95660598870044))) (node (node (node (lf 9740205138888510980100) (lf 954875276826345502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 499755) (lf 6493920524759159963662) (lf 499755) (lf 499755)) (lf 15369543845) (lf 3318163)) (node (node (lf 14295408787) (lf 7379517380278345973806) (lf 14295408787) (lf 14295408787)) (node (lf 1646665) (lf 936831191234314262) (lf 1646665) (lf 1646665)) (lf 860241) (lf 139648916504606)) (node (node (lf 11879637129) (lf 1135023662652194900) (lf 11879637129) (lf 11879637129)) (lf 6510223377) (lf 8121032761) (lf 1144008871808172048)) (node (node (lf 97318524477583) (lf 792723704772952100) (lf 97318524477583) (lf 97318524477583)) (lf 1728667) (lf 3457297) (lf 1116987273641295900)))) (node (node (node (node (lf 1204363) (lf 954875276826345500) (lf 1204363) (lf 1204363)) (node (lf 1450157) (lf 129752774836280) (lf 1450157) (lf 1450157)) (lf 6510338079) (lf 3326245)) (node (node (lf 42333143965709) (lf 7895990184446622285868) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009373) (lf 747675609374965774) (lf 4094009373) (lf 4094009373)) (lf 15638241481) (lf 3449251)) (node (node (lf 253979) (lf 9371900848231422787630) (lf 253979) (lf 253979)) (node (lf 7181279307) (lf 936839987864404006) (lf 7181279307) (lf 7181279307)) (lf 139104933028053) (lf 1135002774548742190)) (node (node (lf 11611234443) (lf 85221278416904) (lf 11611234443) (lf 11611234443)) (lf 134705007206597) (lf 1139548161054703804) (lf 1144014369366392848))) (node (node (node (lf 10000343173) (lf 1135043453861691420) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460773) (lf 6493893499862860808200) (lf 134702859460773) (lf 134702859460773)) (lf 1892581) (lf 3244337)) (node (node (lf 9961448974183116652550) (lf 9150485875051465343020) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564855) (lf 78071231610894) (lf 1564855) (lf 1564855)) (lf 139104127393965) (lf 95668450738192)) (node (node (lf 1351843) (lf 1135006070466150452) (lf 1351843) (lf 1351843)) (node (lf 130306155323589) (lf 9076861030542101807152) (lf 130306155323589) (lf 130306155323589)) (lf 69826975162423) (lf 2013495312)) (node (node (lf 103915728511141) (lf 1062934733606715404) (lf 103915728511141) (lf 103915728511141)) (lf 1108007568553951382) (lf 1024121) (lf 1144030862041055248))) (node (node (node (lf 2617434119) (lf 1116988373152940062) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 7674638245168773726220) (lf 100617327796375) (lf 100617327796375)) (lf 7852564549) (lf 3260741)) (node (node (lf 10035389090457605734408) (lf 1135001672419639340) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 117111747322053) (lf 7674593213570546450452) (lf 117111747322053) (lf 117111747322053)) (lf 1144045712696983726) (lf 10939531292)) (node (node (lf 1368103) (lf 9150539935839179931724) (lf 1368103) (lf 1368103)) (node (lf 1958111) (lf 9076861061328427384936) (lf 1958111) (lf 1958111)) (lf 140204310192311) (lf 6442696720)) (node (node (lf 25841409253391) (lf 1071941932995690510) (lf 25841409253391) (lf 25841409253391)) (lf 1007711) (lf 3178761) (lf 116553869934620))) (node (node (node (lf 1188989885118226436) (lf 1144026463994478622) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1564861) (lf 6051207674188580175886) (lf 1564861) (lf 1564861)) (lf 7449927719) (lf 3514795)) (node (node (lf 954862087049461892) (lf 9150404811357684154414) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57730333745221) (lf 9076861016248450646038) (lf 57730333745221) (lf 57730333745221)) (lf 111830139851395719213236274) (lf 918828892922937388)) (node (node (lf 15637815461) (lf 1135024762163822678) (lf 15637815461) (lf 15637815461)) (lf 7718232147) (lf 136905708437736) (lf 918829986595848208)) (node (node (lf 96218744414351) (lf 91269867438118) (lf 96218744414351) (lf 96218744414351)) (lf 6510321749) (lf 3277079) (lf 963865983540641820))))) (node (node (node (node (node (lf 90119) (lf 918833285130780700) (lf 90119) (lf 90119)) (node (lf 8781505959783715651726) (lf 96767425577008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8389369941) (lf 3490077)) (node (node (lf 1646729) (lf 1117010363385823262) (lf 1646729) (lf 1646729)) (node (lf 1564851) (lf 7674521152677973508110) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3260777)) (node (node (lf 12282159251) (lf 9150485876150976970798) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874249) (lf 8707655926492527198244) (lf 57729796874249) (lf 57729796874249)) (lf 2007157) (lf 1116987276527599660)) (node (node (lf 1044931881714614408) (lf 1144050653250650208) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14430134419) (lf 1040507) (lf 1135002771930857488))) (node (node (node (lf 872488965) (lf 1144026463994478620) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1062977065811017832) (lf 12282388627) (lf 12282388627)) (lf 17114587351) (lf 3309863)) (node (node (lf 112711552835717) (lf 7379508371979579588652) (lf 112711552835717) (lf 112711552835717)) (node (lf 2072765) (lf 9076545759876487626766) (lf 2072765) (lf 2072765)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 1116988373153349678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663115) (lf 9076734924254977064998) (lf 1663115) (lf 1663115)) (lf 139104664461525) (lf 100066497658934)) (node (node (lf 26941055131685) (lf 1062934733338279944) (lf 26941055131685) (lf 26941055131685)) (lf 1098995421161226388) (lf 115457101795695841518534718) (lf 1135017065582231568))) (node (node (node (lf 13221601413) (lf 900814488306286622) (lf 13221601413) (lf 13221601413)) (node (lf 1098977826827436180) (lf 6493893502061884063756) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892515) (lf 3277113)) (node (node (lf 26939175854093) (lf 9150503889449974857772) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564849) (lf 8781532962685419290638) (lf 1564849) (lf 1564849)) (lf 1135037413527748780) (lf 116559171977232)) (node (node (lf 29140078338053) (lf 9371846809433940754486) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854109071898132676) (lf 1108015258624950328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775538391) (lf 116553869918224)) (node (node (lf 6936768500368374268044) (lf 1130485979371716622) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332287332425) (lf 3187075) (lf 136347495694352))) (node (node (node (lf 11208351879) (lf 98962489376798) (lf 11208351879) (lf 11208351879)) (node (lf 1107989974220161174) (lf 1062926485121597452) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15638241477) (lf 3424597)) (node (node (lf 14161207443) (lf 6715425586424339398702) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276696404100) (lf 9076861015148939018260) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449944145) (lf 94568939094046)) (node (node (lf 10847144912192639614982) (lf 1117004865827766348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53331750395977) (lf 2039929) (lf 810742494416699408)) (node (node (lf 91276186993368266130636814) (lf 792718756500865044) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1810635) (lf 3326217) (lf 139646432690204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 96767425839152) (lf 3288719405) (lf 3288719405)) (lf 14832804045) (lf 3440927)) (node (node (lf 13624254603) (lf 138546787385374) (lf 13624254603) (lf 13624254603)) (node (lf 1466539) (lf 6493992582353198022670) (lf 1466539) (lf 1466539)) (lf 16577781927) (lf 3457393)) (node (node (lf 1237141) (lf 918829987938271278) (lf 1237141) (lf 1237141)) (node (lf 13490495625) (lf 8781587017975575740452) (lf 13490495625) (lf 13490495625)) (lf 68727329169461) (lf 819750800632234030)) (node (node (lf 1400875) (lf 129752774959212) (lf 1400875) (lf 1400875)) (lf 48933972254741) (lf 2056435) (lf 1116991671687872528))) (node (node (node (lf 1409392645) (lf 117654187327516) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 1108015258624950299) (lf 29140480991253) (lf 29140480991253)) (lf 12986944728738600517712) (lf 3391789)) (node (node (lf 918828891447050372) (lf 810742497369554988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 792711605648752654) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 3408255)) (node (node (lf 10551816850382935736334) (lf 9372062977818008420398) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928820162573) (lf 7674728336952530599984) (lf 59928820162573) (lf 59928820162573)) (lf 9150688575524852891828) (lf 918844286085726280)) (node (node (lf 33538124849165) (lf 698136016963354636) (lf 33538124849165) (lf 33538124849165)) (lf 103367511432038939215151126) (lf 9408965512754617893054) (lf 112156629106704))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641295902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772698647) (lf 8707529812508821061644) (lf 31339772698647) (lf 31339772698647)) (lf 1089999768121016482) (lf 3473723)) (node (node (lf 44533509398543) (lf 954857685445673004) (lf 44533509398543) (lf 44533509398543)) (node (lf 1613893) (lf 8781587005880947834894) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 139648916504592)) (node (node (lf 10773348927598900822020) (lf 9371864833728054919240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712331) (lf 1062963868517204048) (lf 1712331) (lf 1712331)) (lf 140204444672183) (lf 138546786828304)) (node (node (lf 8707709974640019669132) (lf 792718756098211854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12691900407449987498056) (lf 3285391) (lf 1144050653250650128))) (node (node (node (lf 1122313) (lf 100062001020958) (lf 1122313) (lf 1122313)) (node (lf 1405189058262908980) (lf 9076861010750892507148) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 15906676901) (lf 3211609)) (node (node (lf 46732801187861) (lf 9150395804158429397038) (lf 46732801187861) (lf 46732801187861)) (node (lf 1892567) (lf 7231916392896497319958) (lf 1892567) (lf 1892567)) (lf 7315726385) (lf 109962102112286)) (node (node (lf 11879637157) (lf 9372062994310682837068) (lf 11879637157) (lf 11879637157)) (lf 6510223433) (lf 8121131065) (lf 963864884028997648)) (node (node (lf 91277957943850287122137102) (lf 738675561106538518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1827019) (lf 3244303) (lf 954857684640038940)))) (node (node (node (node (lf 1138823) (lf 109957605818396) (lf 1138823) (lf 1138823)) (node (lf 11879702701) (lf 138002668585016) (lf 11879702701) (lf 11879702701)) (lf 1826911) (lf 3195173)) (node (node (lf 24740152582155) (lf 1144052852273938462) (lf 24740152582155) (lf 24740152582155)) (node (lf 4094074925) (lf 747675607227482126) (lf 4094074925) (lf 4094074925)) (lf 136904835915977) (lf 3252619)) (node (node (lf 10067542152) (lf 954858784957300782) (lf 10067542152) (lf 10067542152)) (node (lf 128107132035269) (lf 8707655927592038826022) (lf 128107132035269) (lf 128107132035269)) (lf 139104664576213) (lf 95668451147822)) (node (node (lf 7181033515) (lf 738675560167014408) (lf 7181033515) (lf 7181033515)) (lf 102762974726248130400632852) (lf 114852565098911132447113276) (lf 918834384642424848))) (node (node (node (lf 4630683653) (lf 136347495694364) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 5239505895649074839560) (lf 64324987297813) (lf 64324987297813)) (lf 942183) (lf 3408175)) (node (node (lf 17043571204103) (lf 819749696624312364) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228243487) (lf 9076590795872761413646) (lf 4228243487) (lf 4228243487)) (lf 139104127590605) (lf 10938990608)) (node (node (lf 86441664369572064459407374) (lf 9150503893848021368884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939109294114897932) (lf 8781587024572645507120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528440148023) (lf 139648916504672)) (node (node (lf 90673421184014633310388236) (lf 792718755963994124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 16577716439) (lf 1040505) (lf 116554675683344))) (node (node (node (lf 2617319431) (lf 954858784151683102) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 9002749775282748817420) (lf 65424633159703) (lf 65424633159703)) (lf 7047258149) (lf 3547567)) (node (node (lf 44533509398537) (lf 9298122878036193493036) (lf 44533509398537) (lf 44533509398537)) (node (lf 97926090784102505085681668) (lf 9076842997451894620174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17114718439) (lf 98966985670684)) (node (node (lf 15369412773) (lf 9298276015816687157320) (lf 15369412773) (lf 15369412773)) (node (lf 16040730767) (lf 9076861048134287851600) (lf 16040730767) (lf 16040730767)) (lf 140204310421719) (lf 98959536406544)) (node (node (lf 26941189316623) (lf 936833944174329870) (lf 26941189316623) (lf 26941189316623)) (lf 1007709) (lf 3449251) (lf 98959536406556))) (node (node (node (lf 9740205138888510980100) (lf 963882476215304222) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 516139) (lf 7231790287708884205582) (lf 516139) (lf 516139)) (lf 7449944167) (lf 3375457)) (node (node (lf 12147925125) (lf 7527091332868290822190) (lf 12147925125) (lf 12147925125)) (node (lf 48933703852101) (lf 936831191771381782) (lf 48933703852101) (lf 48933703852101)) (lf 860209) (lf 783720904101576748)) (node (node (lf 15637815463) (lf 1144030862041153620) (lf 15637815463) (lf 15637815463)) (lf 14027432137) (lf 8120901689) (lf 810743593928343568)) (node (node (lf 131403519221927) (lf 1130517866685792292) (lf 131403519221927) (lf 131403519221927)) (lf 1663131) (lf 3358995) (lf 1144008871808172060)))) (node (node (node (node (lf 1335435) (lf 963882476215304220) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1062957274601717828) (lf 1466419) (lf 1466419)) (lf 8523604055) (lf 3162407)) (node (node (lf 42334217707533) (lf 783720899605282860) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107757) (lf 8560036925811680657422) (lf 8389107757) (lf 8389107757)) (lf 16712016073) (lf 3187075)) (node (node (lf 221203) (lf 963865984212058158) (lf 221203) (lf 221203)) (node (lf 1679563) (lf 8560226090190170095654) (lf 1679563) (lf 1679563)) (lf 139104933028021) (lf 1144009973803499566)) (node (node (lf 15772000427) (lf 882790748243132424) (lf 15772000427) (lf 15772000427)) (lf 121510330671253) (lf 1139548161054572732) (lf 918844280247222288))) (node (node (node (lf 11074084997) (lf 1144050653250650140) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 7674485120582419595272) (lf 134702322458773) (lf 134702322458773)) (lf 1925349) (lf 3424565)) (node (node (lf 9961448981879698046982) (lf 9371846803936382615596) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564847) (lf 1044913185855307790) (lf 1564847) (lf 1564847)) (lf 1135037413930598604) (lf 98966985670672)) (node (node (lf 1368227) (lf 1144013269855109172) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 114355115524152) (lf 114912724033677) (lf 114912724033677)) (lf 69826975031351) (lf 95660598853648)) (node (node (lf 97318390243469) (lf 1130534357749841932) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348821) (lf 8389599329) (lf 117654187327504))) (node (node (node (lf 9597689991) (lf 1135002771930857502) (lf 9597689991) (lf 9597689991)) (node (lf 105015642742935) (lf 8781442889593360089100) (lf 105015642742935) (lf 105015642742935)) (lf 7852564517) (lf 3293509)) (node (node (lf 1543675923) (lf 1144008871808598060) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289221) (lf 7674638249566820237332) (lf 117111747289221) (lf 117111747289221)) (lf 7449976937) (lf 6442999836)) (node (node (lf 30239724199943) (lf 9371900864724097204300) (lf 30239724199943) (lf 30239724199943)) (node (lf 1826959) (lf 9076870070726705397868) (lf 1826959) (lf 1826959)) (lf 9372063017957968363734) (lf 136347495153680)) (node (node (lf 61026049810471) (lf 1130534357884059662) (lf 61026049810471) (lf 61026049810471)) (lf 680011) (lf 3211529) (lf 117653515780124))) (node (node (node (lf 1122439) (lf 116554675683358) (lf 1122439) (lf 1122439)) (node (lf 1548467) (lf 6124994650483552600078) (lf 1548467) (lf 1548467)) (lf 7986798631) (lf 3309923)) (node (node (lf 1237015) (lf 9297978763947629002798) (lf 1237015) (lf 1237015)) (node (lf 48933166948361) (lf 7674593222366639472676) (lf 48933166948361) (lf 48933166948361)) (lf 16577896691) (lf 954857689941966892)) (node (node (lf 15637717129) (lf 1144031961552781398) (lf 15637717129) (lf 15637717129)) (lf 14430150867) (lf 16712122612) (lf 954858784151683088)) (node (node (lf 105015105872015) (lf 936839992360697894) (lf 105015105872015) (lf 105015105872015)) (lf 6510321741) (lf 3375389) (lf 95663954444316))))) (node (node (node (node (node (lf 155655) (lf 963869282075574300) (lf 155655) (lf 155655)) (node (lf 8781505959233624260750) (lf 882802294390292528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6241820701) (lf 3522845)) (node (node (lf 1006739467) (lf 1135024762163740702) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 675618015336906766) (lf 1564843) (lf 1564843)) (lf 1958119) (lf 3342697)) (node (node (lf 14429642899) (lf 9371846805035894243374) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745161) (lf 9002803831672416895012) (lf 57730333745161) (lf 57730333745161)) (lf 68727329415221) (lf 1135001675037114412)) (node (node (lf 127554490237064) (lf 1144052852273938528) (lf 127554490237064) (lf 127554490237064)) (lf 1089988771796639890) (lf 1007731) (lf 1144009971319816208))) (node (node (node (lf 1409359877) (lf 116554675683356) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1071986464089030764) (lf 1482805) (lf 1482805)) (lf 2089183) (lf 3326247)) (node (node (lf 94567463469188) (lf 7527082324569524437036) (lf 94567463469188) (lf 94567463469188)) (node (lf 12685058221) (lf 792711603501269006) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 3539325)) (node (node (lf 10478164998020038606868) (lf 1135002771931267118) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1679437) (lf 9076861025044543668262) (lf 1679437) (lf 1679437)) (lf 139104664461493) (lf 1116992774085738550)) (node (node (lf 26941055082509) (lf 1071941932593037320) (lf 26941055082509) (lf 26941055082509)) (lf 1098999269653250196) (lf 1148555360443678942) (lf 1144024264971190288))) (node (node (node (lf 11074183301) (lf 954857684640038942) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675319459988) (lf 7674485122781442850828) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1990891) (lf 3326265)) (node (node (lf 44531361898509) (lf 9298077842039919706156) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548465) (lf 936826793724870670) (lf 1548465) (lf 1548465)) (lf 1957999) (lf 10939531280)) (node (node (lf 55528894341157) (lf 1135007169977778230) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 9003074065242245660740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775538359) (lf 117653515763728)) (node (node (lf 8707709976289488486564) (lf 738675560569667598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 66526963769429) (lf 3195139) (lf 138546787385360))) (node (node (node (lf 1171591) (lf 1116991671687872542) (lf 1171591) (lf 1171591)) (node (lf 1107986125593821334) (lf 1071933684510556172) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638241445) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 7822230230848925761582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276964839556) (lf 7674584207470803320854) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449944113) (lf 95668450738206)) (node (node (lf 12282355879) (lf 1135019264605683788) (lf 12282355879) (lf 12282355879)) (lf 6510223437) (lf 66528440295513) (lf 819749693805658128)) (node (node (lf 91277957943850287122169894) (lf 85222083723284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 2056413) (lf 3178765) (lf 783720896249823260)))) (node (node (node (node (lf 1106053) (lf 100062001020956) (lf 1106053) (lf 1106053)) (node (lf 3288719377) (lf 1062946279485440048) (lf 3288719377) (lf 3288719377)) (lf 16980353237) (lf 3473695)) (node (node (lf 11476787339) (lf 139646433230878) (lf 11476787339) (lf 11476787339)) (node (lf 1466523) (lf 7231862345302922264590) (lf 1466523) (lf 1466523)) (lf 1892519) (lf 3482023)) (node (node (lf 10134659209) (lf 9150503890549486485550) (lf 10134659209) (lf 10134659209)) (node (lf 15638077641) (lf 9076861023945032040484) (lf 15638077641) (lf 15638077641)) (lf 139104933028083) (lf 900815593925050414)) (node (node (lf 3154485291) (lf 698134917183275016) (lf 3154485291) (lf 3154485291)) (lf 64327403610133) (lf 2056427) (lf 1135006070465789968))) (node (node (node (lf 2483134469) (lf 1117010363385823260) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 1108015261108060268) (lf 31339638464533) (lf 31339638464533)) (lf 843877) (lf 3457325)) (node (node (lf 112161729912964) (lf 9150395803058917769260) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228309039) (lf 8560081961807954444302) (lf 4228309039) (lf 4228309039)) (lf 139104127639757) (lf 3506559)) (node (node (lf 10551960965571011592206) (lf 9372080992216517935150) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 59928551661581) (lf 936845485422542896) (lf 59928551661581) (lf 59928551661581)) (lf 9298262528114529304756) (lf 1135017068199903304)) (node (node (lf 59926403915789) (lf 698139315498287116) (lf 59926403915789) (lf 59926403915789)) (lf 12618104422856248672278) (lf 8523849849) (lf 1117004865827602448))) (node (node (node (lf 1105927) (lf 1135001672419213342) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 8707538819708075819020) (lf 65424767508519) (lf 65424767508519)) (lf 1876069) (lf 3506491)) (node (node (lf 26939175837705) (lf 9298113870836938735660) (lf 26939175837705) (lf 26939175837705)) (node (lf 46734412161093) (lf 9076734911060837531662) (lf 46734412161093) (lf 46734412161093)) (lf 13503584176538450182190) (lf 10938990620)) (node (node (lf 12148121765) (lf 9371900862525073948744) (lf 12148121765) (lf 12148121765)) (node (lf 1827025) (lf 1107999865461997648) (lf 1827025) (lf 1827025)) (lf 136905775440087) (lf 139646432673808)) (node (node (lf 8707709976289488437388) (lf 1130500273023090702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778333) (lf 3293443) (lf 1144052852273938448))) (node (node (node (lf 40133315338247) (lf 109957605818398) (lf 40133315338247) (lf 40133315338247)) (node (lf 171531867463734) (lf 5534689832924518449166) (lf 171531867463734) (lf 171531867463734)) (lf 16443547845) (lf 3277145)) (node (node (lf 10182981046450943836164) (lf 9297969756748374245422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1761415) (lf 7674638250666331865110) (lf 1761415) (lf 1761415)) (lf 893009) (lf 10939531294)) (node (node (lf 11208532105) (lf 9372081008709192351820) (lf 11208532105) (lf 11208532105)) (lf 53331750363153) (lf 66528306077785) (lf 94564442800144)) (node (node (lf 97318524510375) (lf 1062934734277804054) (lf 97318524510375) (lf 97318524510375)) (lf 1826971) (lf 3375377) (lf 963864884028997660)))) (node (node (node (node (lf 1204359) (lf 1135017065582231580) (lf 1204359) (lf 1204359)) (node (lf 11879702701) (lf 10402594872) (lf 11879702701) (lf 11879702701)) (lf 6510338135) (lf 3260709)) (node (node (lf 15944059559941) (lf 6715398563727063498796) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094074909) (lf 7231871352502177021966) (lf 4094074909) (lf 4094074909)) (lf 16712016103) (lf 3277175)) (node (node (lf 1269787) (lf 9150539919346505515054) (lf 1269787) (lf 1269787)) (node (lf 114912455598217) (lf 936839987327336486) (lf 114912455598217) (lf 114912455598217)) (lf 139104664576181) (lf 95663954616366)) (node (node (lf 90068884478223274941366282) (lf 747682759421771784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 134704470319301) (lf 139104664527069) (lf 100062001020944))) (node (node (node (lf 4630814725) (lf 138546787385372) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 6493884492663606050824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 843843) (lf 3457327)) (node (node (lf 25840603766799) (lf 7822320301741961707564) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 882783596854050830) (lf 8523341871) (lf 8523341871)) (lf 139104127590573) (lf 94568939094032)) (node (node (lf 303139) (lf 9371900851529957670964) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 9002947953457562779696) (lf 112713566560397) (lf 112713566560397)) (lf 69826975260727) (lf 1135043456478969976)) (node (node (lf 90673421238059478307651596) (lf 85221546852364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14967038103) (lf 8523817057) (lf 1117009263874179088))) (node (node (node (lf 1543626759) (lf 963865983540641822) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855654) (lf 8707610877302113878028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315693637) (lf 3195205)) (node (node (lf 10035244958226898321416) (lf 9371909854331165917228) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97926681079912863791333380) (lf 9076861011850404134926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911023) (lf 100066497314844)) (node (node (lf 125906229502117) (lf 9372081006510169096264) (lf 125906229502117) (lf 125906229502117)) (node (lf 1958091) (lf 9076870055333542608976) (lf 1958091) (lf 1958091)) (lf 140204310421687) (lf 112155286552592)) (node (node (lf 61026184060967) (lf 85221681332238) (lf 61026184060967) (lf 61026184060967)) (lf 778323) (lf 3482023) (lf 109955994861596))) (node (node (node (lf 1188989884648439812) (lf 112156629106718) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 417835) (lf 7674512145478718750734) (lf 417835) (lf 417835)) (lf 7986815079) (lf 3408225)) (node (node (lf 14295408773) (lf 7822239238048180518958) (lf 14295408773) (lf 14295408773)) (node (lf 57729796874309) (lf 8560226081394077073430) (lf 57729796874309) (lf 57729796874309)) (lf 7047094321) (lf 810742501865848876)) (node (node (lf 15637733513) (lf 9298276022413756923988) (lf 15637733513) (lf 15637733513)) (lf 14027423944) (lf 66527500640313) (lf 819750793317302288)) (node (node (lf 105015240155279) (lf 1062939682415673380) (lf 105015240155279) (lf 105015240155279)) (lf 9224371956932425629850) (lf 3195157) (lf 819750793317302300)))) (node (node (node (node (lf 1335443) (lf 112156629106716) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1130531063778312272) (lf 3691421747) (lf 3691421747)) (lf 6376054815) (lf 3211559)) (node (node (lf 42334217805837) (lf 9150368781461153497132) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107741) (lf 8707610878401625505806) (lf 8389107741) (lf 8389107741)) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 1269907) (lf 9150548926545760272430) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 8707800042780114944038) (lf 15772262603) (lf 15772262603)) (lf 136905641205973) (lf 819754099167117364)) (node (node (lf 11745452171) (lf 936833943771676680) (lf 11745452171) (lf 11745452171)) (lf 134704470204565) (lf 1139548160517701820) (lf 954873077803057168))) (node (node (node (lf 13221568645) (lf 1144052852273938460) (lf 13221568645) (lf 13221568645)) (node (lf 846776247694688404) (lf 7674638242969750470664) (lf 846776247694688404) (lf 846776247694688404)) (lf 1876131) (lf 3424567)) (node (node (lf 11745222795) (lf 7822338316140471222316) (lf 11745222795) (lf 11745222795)) (node (lf 2089151) (lf 1107963581578018830) (lf 2089151) (lf 2089151)) (lf 1135037413930598572) (lf 100066497314832)) (node (node (lf 1400995) (lf 9372062981116543303732) (lf 1400995) (lf 1400995)) (node (lf 130306155323533) (lf 1044949469739221048) (lf 130306155323533) (lf 130306155323533)) (lf 113039213253971786519461942) (lf 98959536390160)) (node (node (lf 130304007577765) (lf 1107970729880502284) (lf 130304007577765) (lf 130304007577765)) (lf 66526426882133) (lf 1024097) (lf 1117010363385823248))) (node (node (node (lf 11208302727) (lf 1144009971319816222) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 9002803818478277361676) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 3342661)) (node (node (lf 82814444134824463330082835) (lf 9298276000423524368428) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1026937276964864197) (lf 8707655917696434176020) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 909421) (lf 136350381572124)) (node (node (lf 56628540203047) (lf 963882476886474828) (lf 56628540203047) (lf 56628540203047)) (node (lf 1958031) (lf 9076897092324469669996) (lf 1958031) (lf 1958031)) (lf 9372063017957968363702) (lf 138546786844688)) (node (node (lf 34637770711055) (lf 698140415546802196) (lf 34637770711055) (lf 34637770711055)) (lf 104576584825608356753915930) (lf 3227913) (lf 6442696732))) (node (node (node (lf 13490004103) (lf 1117009263874179102) (lf 13490004103) (lf 13490004103)) (node (lf 1548459) (lf 6493929531958414721038) (lf 1548459) (lf 1548459)) (lf 16040927463) (lf 3342691)) (node (node (lf 30238650327059) (lf 9371765740242601426990) (lf 30238650327059) (lf 30238650327059)) (node (lf 57729259970569) (lf 8707610890496253411364) (lf 57729259970569) (lf 57729259970569)) (lf 16443662547) (lf 94564442800163)) (node (node (lf 15637815433) (lf 9372062999808240975958) (lf 15637815433) (lf 15637815433)) (lf 16309199059) (lf 16712122600) (lf 963865983540641808)) (node (node (lf 131403384938639) (lf 1130517866820010022) (lf 131403384938639) (lf 131403384938639)) (lf 8389402717) (lf 3391773) (lf 1116988373152940060))))) (node (node (node (node (node (lf 286727) (lf 98962489376796) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 936845489918836784) (lf 1450033) (lf 1450033)) (lf 6241755165) (lf 3359007)) (node (node (lf 5033287691) (lf 1144031961552699422) (lf 5033287691) (lf 5033287691)) (node (lf 1564827) (lf 8559964868217642598414) (lf 1564827) (lf 1564827)) (lf 16040911015) (lf 3162479)) (node (node (lf 14429905047) (lf 7822338317239982850094) (lf 14429905047) (lf 14429905047)) (node (lf 14027399365) (lf 1062939679261130788) (lf 14027399365) (lf 14027399365)) (lf 66528305913909) (lf 1144008874291871788)) (node (node (lf 127555161342088) (lf 9372081032898448162936) (lf 127555161342088) (lf 127555161342088)) (lf 1744981) (lf 2072827) (lf 918833285130780688))) (node (node (node (lf 2483101701) (lf 1135023662652096540) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579237) (lf 1130534364192292972) (lf 31339638579237) (lf 31339638579237)) (lf 6510338137) (lf 3326251)) (node (node (lf 112159649513604) (lf 7822230229749414133804) (lf 112159649513604) (lf 112159649513604)) (node (lf 16980091061) (lf 7231916388498450808846) (lf 16980091061) (lf 16980091061)) (lf 8389501029) (lf 3359103)) (node (node (lf 10478164998020038606860) (lf 1144009971320225838) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535388921925) (lf 936845484885475376) (lf 44535388921925) (lf 44535388921925)) (lf 139104664330421) (lf 1135007172595253302)) (node (node (lf 59926672416805) (lf 1098963530357309448) (lf 59926672416805) (lf 59926672416805)) (lf 1761367) (lf 1148555360443547838) (lf 954875276826345488))) (node (node (node (lf 13221666949) (lf 963864884028997662) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 6051198665889813790732) (lf 1499191) (lf 1499191)) (lf 1925283) (lf 3359035)) (node (node (lf 26939175854089) (lf 9371864818334892130348) (lf 26939175854089) (lf 26939175854089)) (node (lf 12752224432) (lf 8560226076996030562318) (lf 12752224432) (lf 12752224432)) (lf 7449960495) (lf 136350381572112)) (node (node (lf 10773132750418740527108) (lf 1144014369366736950) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898132620) (lf 9076861041537218084932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204444672231) (lf 6442680336)) (node (node (lf 8707655931444491223180) (lf 747682759824424974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769417) (lf 3219847) (lf 139646433230864))) (node (node (node (lf 1237127) (lf 1135006070465789982) (lf 1237127) (lf 1237127)) (node (lf 1107989974220062870) (lf 7674728317161321299980) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16443613413) (lf 3359063)) (node (node (lf 1220629) (lf 7896017207143898185774) (lf 1220629) (lf 1220629)) (node (lf 1761481) (lf 8707601875600417259542) (lf 1761481) (lf 1761481)) (lf 909393) (lf 98966985670686)) (node (node (lf 15503646887) (lf 1144026463994642508) (lf 15503646887) (lf 15503646887)) (lf 53331750395921) (lf 66528440295481) (lf 900814488306286608)) (node (node (lf 91277957880799342247591950) (lf 1130517865612050452) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1810587) (lf 3244301) (lf 810742494416699420)))) (node (node (node (node (lf 1138821) (lf 1135007169977434140) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 1071953478740197424) (lf 3288702993) (lf 3288702993)) (lf 16980353229) (lf 3490079)) (node (node (lf 7453250302387237781643) (lf 1135043453861691422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 7674584203072756809742) (lf 1400987) (lf 1400987)) (lf 1908841) (lf 3359091)) (node (node (lf 1237129) (lf 9371864819434403758126) (lf 1237129) (lf 1237129)) (node (lf 14027399305) (lf 792724797640802342) (lf 14027399305) (lf 14027399305)) (lf 136905641320661) (lf 954858789453594670)) (node (node (lf 7181017131) (lf 698136016694919176) (lf 7181017131) (lf 7181017131)) (lf 64327135043605) (lf 2072701) (lf 1144013269854748688))) (node (node (node (lf 4630618117) (lf 1135024762163740700) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 1108015258960576620) (lf 64325255864357) (lf 64325255864357)) (lf 876645) (lf 3506477)) (node (node (lf 1171471) (lf 9297969755648862617644) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 8707655914397899292686) (lf 4228309023) (lf 4228309023)) (lf 139104127639725) (lf 3539327)) (node (node (lf 10551960982613777399830) (lf 9371846808334429126708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827885064449117683724) (lf 8560226095687728234544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023543) (lf 136350381572192)) (node (node (lf 90671650296583557193433100) (lf 738675560435449868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16577650899) (lf 1040509) (lf 1135019264605519888))) (node (node (node (lf 1006706695) (lf 1144008871808172062) (lf 1006706695) (lf 1006706695)) (node (lf 65424767508503) (lf 738667308461096972) (lf 65424767508503) (lf 65424767508503)) (lf 7852597349) (lf 3522875)) (node (node (lf 44531361882121) (lf 9371900847131911159852) (lf 44531361882121) (lf 44531361882121)) (node (lf 55531042086981) (lf 1044913185855569934) (lf 55531042086981) (lf 55531042086981)) (lf 17114718443) (lf 94568939094044)) (node (node (lf 11611185285) (lf 1135017065582428232) (lf 11611185285) (lf 11611185285)) (node (lf 1958097) (lf 8781695128555888640080) (lf 1958097) (lf 1958097)) (lf 136905775440055) (lf 94560953024528)) (node (node (lf 1433647) (lf 85221681070094) (lf 1433647) (lf 1433647)) (lf 761939) (lf 3326211) (lf 94560953024540))) (node (node (node (lf 1188959098322862084) (lf 1144024264971190302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 171531867463732) (lf 6124985643284297842702) (lf 171531867463732) (lf 171531867463732)) (lf 16443547813) (lf 3359067)) (node (node (lf 10182981059645083369476) (lf 9371756733043346669614) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 126458200129670) (lf 8707655918795945803798) (lf 126458200129670) (lf 126458200129670)) (lf 892977) (lf 138549404860446)) (node (node (lf 15637733541) (lf 1117009263874277460) (lf 15637733541) (lf 15637733541)) (lf 5436416017) (lf 8121032793) (lf 1116987273641295888)) (node (node (lf 97318524510351) (lf 747687708499165220) (lf 97318524510351) (lf 97318524510351)) (lf 1728715) (lf 3408145) (lf 94564442800156)))) (node (node (node (node (lf 1335431) (lf 1144024264971190300) (lf 1335431) (lf 1335431)) (node (lf 1450159) (lf 127553751547960) (lf 1450159) (lf 1450159)) (lf 8523620447) (lf 3309861)) (node (node (lf 24740957921293) (lf 7822203208151649861676) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107765) (lf 7674593210272011567118) (lf 8389107765) (lf 8389107765)) (lf 16712016101) (lf 3342711)) (node (node (lf 237595) (lf 9298113871936450363438) (lf 237595) (lf 237595)) (node (lf 1044949476249731208) (lf 7674728331454972461094) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104933028069) (lf 1116988376039227438)) (node (node (lf 11745468587) (lf 792718755695558664) (lf 11745468587) (lf 11745468587)) (lf 117112149942421) (lf 1139548161054703836) (lf 1135007169977434128))) (node (node (node (lf 9463472261) (lf 139646433230876) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025196665124454420) (lf 7674476113383164837896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 106994141370981130044981282) (lf 3506479)) (node (node (lf 81604190059559036492267526) (lf 900814489917128748) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8523341855) (lf 936826793187803150) (lf 8523341855) (lf 8523341855)) (lf 130307497500845) (lf 94562496643088)) (node (node (lf 319523) (lf 1116991671688233012) (lf 319523) (lf 319523)) (node (lf 121510062301381) (lf 9076734929752535203888) (lf 121510062301381) (lf 121510062301381)) (lf 65428660084791) (lf 1144052854756982908)) (node (node (lf 90673421238059478307602444) (lf 936833944040112140) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16577650839) (lf 1040481) (lf 1135023662652096528))) (node (node (node (lf 2617368583) (lf 95663954444318) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 792710503989641228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693605) (lf 3227973)) (node (node (lf 10035389090457605750796) (lf 1116987273641721900) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97926681115941660810297348) (lf 9076870019049658892302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114718383) (lf 6442737692)) (node (node (lf 8412526040113556504708) (lf 954875277631717452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663119) (lf 1108015258624950360) (lf 1663119) (lf 1663119)) (lf 140204310323383) (lf 116553869934608)) (node (node (lf 61026184060943) (lf 1062934733740933134) (lf 61026184060943) (lf 61026184060943)) (lf 778315) (lf 3514795) (lf 112155286552604))) (node (node (node (lf 1188989885118226438) (lf 1117004865827602462) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 94905178124558540946620442) (lf 9076464695083194810382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047274535) (lf 3473761)) (node (node (lf 14295670933) (lf 819750796135940142) (lf 14295670933) (lf 14295670933)) (node (lf 44535120437257) (lf 8781587010278994346006) (lf 44535120437257) (lf 44535120437257)) (lf 13577299093589848621104) (lf 819749701120606252)) (node (node (lf 11879620745) (lf 9372081013107238862932) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 136905775554793) (lf 900815587817930768)) (node (node (lf 131403519221903) (lf 792724804284579878) (lf 131403519221903) (lf 131403519221903)) (lf 1810525) (lf 3277077) (lf 954858784151683100)))) (node (node (node (node (lf 729663413244969092) (lf 1117004865827602460) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12282405043) (lf 1062963871671484496) (lf 12282405043) (lf 12282405043)) (lf 8523603999) (lf 3227943)) (node (node (lf 81000834017453136196747268) (lf 9297942734051098345516) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548469) (lf 8781397854696597929998) (lf 1548469) (lf 1548469)) (lf 16040960235) (lf 3375485)) (node (node (lf 1269899) (lf 9298122879135705120814) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 8781587019075087368230) (lf 13758980235) (lf 13758980235)) (lf 136905641205941) (lf 1135006073083625524)) (node (node (lf 15772016811) (lf 85221278679048) (lf 15772016811) (lf 15772016811)) (lf 990909030104334484) (lf 2089087) (lf 109957605818384))) (node (node (node (lf 10000375941) (lf 783720896249823262) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574692) (lf 936823495189987336) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1925351) (lf 3178809)) (node (node (lf 95667109314694) (lf 7896125292435443646508) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819292335) (lf 882783598196326414) (lf 12819292335) (lf 12819292335)) (lf 1067481769849749676) (lf 100060054863888)) (node (node (lf 1466531) (lf 9372080995515052818484) (lf 1466531) (lf 1466531)) (node (lf 130306960629957) (lf 1071971067906097208) (lf 130306960629957) (lf 130306960629957)) (lf 113039213253971785714155574) (lf 100059182235664)) (node (node (lf 130304812884133) (lf 698139315632504846) (lf 130304812884133) (lf 130304812884133)) (lf 53332287348809) (lf 991329) (lf 1135024762163740688))) (node (node (node (lf 1122439) (lf 954862082686615582) (lf 1122439) (lf 1122439)) (node (lf 855784546461073558) (lf 936825693676175372) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906709733) (lf 3391821)) (node (node (lf 14161191059) (lf 9372062976718496792620) (lf 14161191059) (lf 14161191059)) (node (lf 954875284611965060) (lf 936830092259754004) (lf 954875284611965060) (lf 954875284611965060)) (lf 7449976913) (lf 138549404860444)) (node (node (lf 10846928735012479320070) (lf 9150548943038434689100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1071978771065159822) (lf 9150697582724241866934) (lf 139646432690192)) (node (node (lf 61027123585063) (lf 738675560972320788) (lf 61027123585063) (lf 61027123585063)) (lf 1827037) (lf 3260681) (lf 136347495153692))) (node (node (node (lf 1122437) (lf 1135023662652096542) (lf 1122437) (lf 1122437)) (node (lf 1548443) (lf 675618013189423118) (lf 1548443) (lf 1548443)) (lf 16577798375) (lf 3178857)) (node (node (lf 47832447049751) (lf 7896107279136445759534) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333810761) (lf 792723698129174564) (lf 57730333810761) (lf 57730333810761)) (lf 16577880243) (lf 94568939520044)) (node (node (lf 96768164659336) (lf 9372081014206750490710) (lf 96768164659336) (lf 96768164659336)) (lf 14295916691) (lf 16712106216) (lf 95663954444304)) (node (node (lf 7010555477762724118670) (lf 1062940781927301158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510321693) (lf 3440925) (lf 1135002771930857500))))))
set_option maxRecDepth 524288 in
private def p17282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c048800301c6091c0288053009e01340f68aed15d210bc5ce41ed848e01b40288053009e195c028804f009a04ec2468b9d13b60c1c177834b06a20d3c1a688151386270454481ed02e605ac0478a8714f229fc32d83f50706007c54280470d0e08b453649db95022baa4ecc1390092007a462c37b07e922e6172837305c5204e11686868beb03bc2fa86408d0f001c00084730aea114c40940e38006091c067806d00a6013c035804d0d0e2e740718b1713f62a5c4fe80bf06ae0d6c085800f00322b6458a8b1902120e9c1db83b105ce2c8c1fa856907920b8c23184710309038e1238b9d06a22a544e489c7069a0d2c18382470cd60bbc24088b907ea038c08448b9866e19640c248a3858a0a42343c053019e1a1c06680031146085c588433f88d20cfc17243c9870e0e641e482311641228e029804f009a0d4454a830706960d3c1a68a9f0cd60bbc2408a9b09b62a7419c83748cd70c1c4e389c90cd51a1e00180cd019e01b4027806b000e0004085868711462aa453a8ac5156e07cc0b9816b15962b1c547857508e622da451c04d0276123404881f103f207f45958adb164e2cb45048a07118a2cbc184846302de0bbc580835706b60e9c1db83b1045a2cdc1fa856907920e1c1c682dd166a0cfc59884a3038e06b422588b90a22228a1e4c00500020f222fac69d0be923160f881fd1666281c50481fb03f2013409d848f037f062402480bd003e038414881bf09b62cc20dfc04908e206fc14f81568d0f033400182170d0d22ee4ed89d907e922de229822d102712440a587e98b861a02343c04d091a013c1a88aa7139a272c336c30705de0d2c1a6866b87620fd432dc33706e91966238804905c11336338865a8007000c12380cf00a2014c02684cd0cb22e7457446598216033c0368053009e01345ce8a9716322b6458a80bf003204241d383b701da15a459144cd848e000c266805100a6013c0268b9d0caf0d4453d44cd82161332076c38b000a000407643c981de2e141e445c38d3a184a266c06d00a6013c0268b9d06a20d3c54c8a6f15262a7c1c584cd15360c342e146198aea2a122e8c5d10c31181e08582cb00da014c027806b009a0d2c1a8834f0c0e2a4c5378a99153e0e2c2668a9b0b87120417783a7076e170c5514607827607b424682ef02d60414025801f0bef047c04745e7871613322f2c053009e0024002800115522c4456d8b27165a0d741c58b33099a2cbc0b78b0108ba08b45ca82d6899b0024000845108e615d426645c9819a01b4029804f009a0d445488aa5155629c4246838b05de0e9c1db8ab30b8715a45c3832506e9135e004800106a20d3c1868aa5155629c45568ab10aea0e2c2288473099b12445c082d681db0f245c3866b0d3a02642fa80ec89331a24336442f950607c45744003819a033c03680911762000c04c82bb00a2013c02682170932133421784d71181133615d84cd06360b2c2e18aed068a042c207840b15b62cb41c588cb0b6223322e1c3730b6e22da26bc5b1058e0a8c4624499809e014410b82bb009a12642178b9f118d126615d8499099b0a840cb81c3027213345048a0715522bb414880bd01c2053c00f44cd832e0d445d4449986360aec165849906e62bb41a2810b08162b6c596838b173e233a24ccb9f1175027e5d1860680072ec406680cf00da01440298009000a00040018813064a0cb410b809f15da2c440858adb165a0e2c07685f70b96196416b845108ba2cbc0b78b00813f085c15d809f085e1fa204fc04f00d6027a217c2bb1731000e5d882bb019a033c036821700060c9419684d7009e014410b82bb0596091c029806b009a0b9c04f8a09140e2aa45768b11166204240fc831701c2126414882a30542130a04fc30d06a20d3c5578203033e065c0c4846b097d000e067821717620aec066806d012200240018001013e17942f385c30b921a1c32b82d5085a10bc26684d797321fa2266c051009e085c5c981cf05962eb426b84cd06a22ac25d8c0cd019e01b404880970136204c5d8481586a229f2409c21705762ecc40985b1058e0a8c40a4bb380a2085c5d98b93801200140008aed02162b6c596838b01da2e4c1694bb386e616dc40e4bb185762ec45cf881697630b2c10b8bad175f135c21282bb17552eb6411883706e60c6c1a282e7081620c459683bb10512eae2c485a897530d3c1014a8183e22a025d3c13b02d12e961508219058d2e8e354867281eb03c407a801e9743102c1cf4b9f8b12109426b85a8973b04ec24681689737195434e864097330a841634b978ae213da5cac0ef172719645c8c6890bed2e165c285f4971f161c2ce4b8d8d3a1952333c6a90ccd19a62fe86748c571a8c31545d38ba619a25c5c217058d2e2632d86710c2d2e1e004800105a60f2432a8b858d3a19aa5c1c49b0af92e0632a869d0d012dfe27e83848d17120c2ae45d58baa1a2a5bec13d027e0a425bdc5d50be2035a2fec6a30bf92de60a682a503851b06360801e96ef0ef41bb839296eb12a40da4b73822e10240924b7188da0b8a5b7c69b0c3518d634686348c631aa43184b6d86f60e82350c6a30d412dae354860696d31ab4307c6790c1d1a9e35486a696cf0a940e245d78bae180a5b2c117012e049c5b1c0d716c317f435185ee96bf2d7c46180990edd2d7e04b809d0f59) (ReplayFast.packedGroup 6 0xeba451c35b07e9205603383b705dd204e063806e8987016426147a5808e0b8c170839b06360fd20cbc24d032e01e22f4c69b0bd1191e354864704ed19b6240866c8c7b04dc31e465588be01da312c2a704790e9632a862487470e8c1f083a48d3b0a840e14431886210b434bc24b02c51a4e18d835e80f304dc03c46878b4210ca080c0db02011a0e1bf83f48683117c021830906820b82336c4630a7d0ebe1d783f48cd710841fa4663807e029a32bc5410895195632886968c9f006405545698b6e1e9203cc47b0ad101de24f84be800301dc00080788a7f0c2424e453d8bfa18221f4c3e90ca910ce29f84330a79190e014845889fb04dc12584fd00ed18f60e981608adf15bc2484639888a136222cc2c908b20e2416b438d86160e32316c37b077117861c582d684cf19c42f0426584ca0a0c1334031826a00c22fcc1370bf1186e30f85eb8d2617aa2fcc47700b2058a261c13701b6092c0b181010c42091634485f88487091413d824287cb0f941ef82c10b4d1306261843b09811866346862c8c2706340f4460788e2055a1cbc39707e917d624f84d88bcf0afc12f45e5887210ec26c45cb813620722e4c6510d09052609a802d035a0522275caa9159213ac56345c7811202fa0b4c13b091605a22e2c2770ca6193a2d5c6990c7916a604480a68b3b047c0534199827a066400f4569849a058a2b3c21f0521159609d8487089513f60b184db96de176226bc0730c260fa634e85da87931a4c31c43ab96de19fa1cac6990cc50e3601e82e2869b002c308869b0b810b5616482d4868b0f9c1f98344869704d40a443338b160cca19bc2c908a20bd416a433389fa0fd2018c22d08a600c40a5432f88a20be4248419784d6186c34d863e811b065c04680be815b149c2cd40a98152003c05642dd86ce035a12ec40b05b20d1212dc589084615642d34259857a08e62c485410b4d07ee24f806c83eb0cbc1e8833283df162415e85a8837f0eac2e9860a837b16bc2dc8982837316bc44640ed8b7220ca070c40f0b39023e190858d084a133c2d48285094501b62c3859b0b3a13ec233844a80a3176c025c00b0b8e1712004c5890a82169c1f48500800f118c16e400588a60522001c00500060334067806d00a2014c027800915da2a0c574817315ea05ac5728af10ae2001c1ae8af6800f2bd42398453000e2bc2004c00500a2014c027865700120014028804f06a20d3c5444009800a0144027804b02e600241a8808e8013012c0b58173000a000c0368051009e0d445438a7914fe11cc004408f950e186453f404b800a0334028804f10290026229800789221a0c2e5864304d900160038003019e01b4029804f011e06e454b8b15163215cc58c8b1502162b6402680ed000a2c6c24082ef06122c5c004817915f500161ae8b1f009a204c2f38afb162e001402580be800b0d7458f85e7162e204c57d835b06ae00640708471009204e44fe89fb037a055c1128005070e0e3419f8b2116fe0fd2070cb1f09b62c72025c471009204e44fe89fb009a07d40f780bd042627640ab80e1044a0a44002804b071a2c82076cb19162a042c56c89fd13f601341d383b50762041c0768b1705ce0d5c1fa83c912820e34590846d05c6003c10b80be8373001c029804f009a0d445498a99037215a42ba8aa315360edc0fc41b9800e013c02983511532042c537800300da01340dc81bf03f30c340f6c48105dd06fe0278053069e2a7c1a6834b1526271c4e4806b153606142f38a95060e0124238865911720cdc1c383f5000a0e541188aa08373001c027805306a22a640858a6f00da0e9c1da80ed152a0d2c335408f800e03340678053009e2a441a88b10809711b402481b90472055a003c1bf04b2096c12e808f0096000c067806d009e001c000810b03da2adc5668a75158a15a40b9816b158e07ec54741ed809a001c00081f106ba02fc0b9816b023e02340fc81ed16aa2c2c5708b3f169e07ee23a88b683db07b40fcc1f916762cf42b28b4083f307e45a4856916a107e62ba8567169907b60f68a13114507b6003800103f22b7c5848b49045a114c0f641f99146279c4f98813143907b6135814b0b8619020dfc08f0096033c036804f009a2e740f881f302e605ac55b8acb158e2a3c0858a7510262b12047c04b091a0334067804f1552023c59581bf009a041c177835d06122ccc2708b2e837f012c06680cf011e2cac0278aa9091a04ec001806d00d601345ce81fd03f207ec59981bf06120bbc1ad83b7166e10bc2d08942837f2ccc5038a09037e2cba002c005000217d4135408f80960334067806d02161792025c48d00da013c02681ed06a2012c2e48b9d02e605ac026810b020e0bbc1a7830715862ad45608abf151a204c539404b83da0d44246813b009a16ac177834b069e0dcc18685c9173a09740b5804a801311740048001071608b416b8b9b04d5012e165806d0122013c035804d0216040c303804b09ae007c08f808f033215f432dcb5f103e026c3f8460795a62b4455e8ad70bce29da2e4c21703d916ae0f68091009a16ac0838b9c8b570b9c30344d789ae2b3c2b38ab889af15a42b28aba885f16242d541ed891a0334027804d06a227344e581ed0cda2a9a0f6c04f00da0334246804d03da0bbc08584d683db0b9c08585c881c71a243214003819a)) (q (ReplayFast.packedGroup 6 0xd3c5a985df0932176c5c683a705ce0f2c1b28337048a2d1a16fc023009e2502001c003000109262ba8b5681df03bc34c8b5883fb118c18981fc848b011c33d41fd80860eaa0f6c16f161907361ab88a2835708bc1c740ef81de2ce42748b5a81df2d6c0158a4105be03bc5358173164a11e40d581cd15aa0214060861a839b00ac5208351048a2d4a0d5cb5b02e62c940158a4101de29ac16f81ab16a6073419741df88ba0b520e6c479004603040e641ab96b605cc5928479168605e4586802b148203bc535802305be28ac5188a2d145e033c1c681fd00e613f456a85db0bb22be40328b8d0b862dbc0f6835b02c2250c1da83b106ae2d1c0ed81df04920fd423183f70f4a2b8c1168147029606ac22d85c516ba1a941cc82d3000e103c3d1438f88b6052a1c6c2f1005629040778a6b00460b7c06780730bb62e341ad8309168d0d6e22e8670869b03dc120431d863a128a16fc02b1482014c0b98b2481df2d6c0b98b2508f200ac520805302f22c3416f80ef02c20784197c35115a903be0158a41004e188c133807505e22d5c17d8b47008603ba16fcb5309ce2d6a135c02b148209161808b5683fb11e402980c9039b078403984db02c1071e5a381778056290417d8b5682eb0e3c5ae417186120b820b6c57116b100b601681a5069500ce019822d029504d61ef83b8820303dc5b6408986f619aa02cc03508ba0154116865d0ba2052a02ac38b05ad00ae087817116722be402c8ad500aa017c0158b59062205d40f68b25074e074c5a1824b02be188412281010d4500ae0b88b39005611cc5ad834f02ed00ae02c81711672022409a8b2500560c3c0bb4135874e017c0b88b3902da0bbc09a408995f20224592811115c6130c5a1416d85e20732044c0830057017c0158a6b16ae12340b6842116862c341dc837b04d605b45868453168615d401b808909222d1c17f82df06762d4a077c463075502261978575168501665ab802b14d62d0c2b98af9011205c459c80ef0c8218fc2e18b6f03fa071c5ac8175164a01640af81d50d21071e0e38b0c83fb016c0b88b39048e092c592817503fa04d45ac40ef961a03bc123834d04962d640ba8b24869b016c0b88b39091e06040fe813484d71a042e181c780621a8a077c26b045a1a8a044c08900b628c4516816d02f62d0c5928b5900b211dc34b857516de19fc1978b4708e22764185838d06ae0d6c32c840b0d0500ae57c8b5700562b5404184f501de05b40bd8b43164a09945ac867d05fe1a6a077c4f5012205c459c8b0d038e00b40d28767069a2d1c5a1803d02222c3457180db045a1d8c0a382430c2a11b45c882e3070e03ba27ac1711672034434d434d85e61a6a0bbc4f516a504d62728b5a80571a8c0158af901b605c459c80c3010a01545a18135161a2d0c57c816d02f62c941328b59049611dc33c4135805602440a08135034a08b40e386b7069a051a0b8c17702e22c920e6c30b03990d4e23b85c30d0215ba0bbcb5706a60444571817d02ee2d645a18b0d08ee00c43f4869486a71aa45a9835315aa015c0888ae302fa2d6423b817716862c34018861116de05840f0834f16b51aa65ab82ff02fa2d62349c4210d251a8e0888ae286a705f41a98b588d370d445a9435386a613c45a9435386a61a662708b5a8d2b05dc5a18b0d0aea114c248469186ba2d6a0e6cb4716ae2b5402b8477168615d40b181cd04962b8c0868af8859300cc16441fd83fa121c5d3468f8a1a112a164c38b05911a3618d83428cc30b04148416388a215d40b1402f805e1982344c13b003d19f612587908cf70e745b8431f863e17da33cc1370d7e250c2e686228ce30ca416a466f88ee0582177c48505dd198619483368cbf15fc27d857c8c37078405cc0b90c360582246c48d05dd194e14c8b64832f014c0cb465185362dd22c9c04f116d10c602c8430800b04d400240ad8b0e02b2092c117024904ae08c812a8263046409842d38b02164a0a3c135028d052e09a814a824f045c0934129822e04a2090c1170241048e08b812285930b241694133823204ca097c119025d04b608c812c82bf04dc0af4161826e05822d1c5830b45193617c86788c0b194c30241958ca206522d3c6510b4d191632886448bc719442f145cd8ce21732325c68d0cc117c634685f08c771a6431d45c18d461702324c6a30cbd181e354860687bb1aa41ee40dd8d520372313c6890d29002e34d800a89f31a4427c46078d1e13e221bc67d086d17ce33d843687bb19bc1ee42778c9a09da2e7c64b04ed17063248276832b189c0ca40dd8be60372005c5c1001517362e6800a8b4f173c00544578272181a0a4c457029103862c380e081cb047407245018b1614022d2c5890b4916362c485a682af04e40ab44a38b1a128a2cdc5870b3516662c385988b2f161c2cb44898912205212dc2c104b527ce0348b9c939311dc0e643ab86760b820e6c2f91391058e23b81370756058a0e3c1c704fa07324f3c3e306bd178617c85e093b7021405c467980661782301c60304ee19e432649cd8906127c22549c980660cbc5c085e087570eac24845e1859211442f049c3827606124e0c01901f10e5e1cd8396871f0e3c16bc2c905ad250e09b81628d2f04dc23b86969283030403948b9804a01d245bc4770c7917262e485e287670fa403a43af8766) (ReplayFast.packedGroup 6 0x288400180ef060210ee4eb832b86a2287a0a3c5db0b86051c50c4315847a22920ebc39f071622f20b7c14902de185a0eac61704ce000a0bac45b02e9060e0eb843b137105d60c1817504fe0a3c0e4811d050e047c00f813b04020c540ea844103ae115c4dc41d7834a06a44fa41d583aa075c0e98a0083ab0fcc1f683e707e2271c0ea88ba862b047c05f418382ea09fc14781c9023a0a1c08f8a0d1366283c4f881ad003e04ec10089f70882078405f89ca82eb09fc14781c907e604741f3811f089a28344d9845b03060d2400f813b087a05d20c1c9f1035a047408f844f06560cb45038a05003e04ec21e82e1062a0c4c0c1445b823a047c22cc139003d115e4d889ab135e074c0d38440889b13bc226444f823a047c37c801e889b113408e811f003e04e421e844f143605d61f983e708ae05d4170445786160c240c1444f84fe0a3c0e4813913ea26e40d283f307ce0b2c1a486f906520d3c50f444d823a047c3444441823a047c379801e8877069c4d740ad881a0a9c0564431813a049a1f5c3c3078a1e821f4c5150a4a112a1e5c3ff072106de1f783eb077106ce0db827103650e4614c8097024d0c9e1ed832707210f262a484230b19041621081050771098e2ac8262876b142c11a40e5870603921d9c2a3171d04ce20f82b70a7604ca1cdc20b031a12ac04e81b484c7041c1314399844e191a1cbc42303dd0e3e19185f6871b110431c413381fe168c5b48132870b191c31481b086ff146c11f435586aa07a21acc42503dd0d5e2a5858c86ab183c31b4353831a082c0da43378a36166a19ac5cd0be50c162d5860a85cb0dfc07242dd8c0a1992137c2eb089506560ca843684d70a140e2424987ae0cc20f9c09d03e5091629d80ff04ad07ce166812903e607d2094c29308020274075812883e7192c30041ed82ca07fa0e3c09b016a082409882dd0be21832016c45d005905de2308463168903be027881281bf00d40d58b8908b100ae077835d0055001622980270bb617642e18b6f000a052c3378293031a037a085c027019a135c0f94003800601d206fc47700a619bc06f894281c718cc0f440df843a0ab40f486350b9d01c601483b308b1009601288b907d21782015cb43038e00ac5208ad5009e05dc5a3802903da01cc2ef80e30bb22dbc2ed8b8d01be01c4592810b16ae2be4132824b08621e5413683c505ad07b656a802b148203240f641c7838e05de0bb8b5683bb114c0138477009e176c2ec85c316de00140a585930cde250c10e829303b20774108c6470c5206d20bbc17714d62b540158a4104222d640fe8b53019209ac1224211842205dc5358071164a00ac5208ad5060a092412280c701922ce45a9833b015206840dd8b0d004e0d4c002424584220912124c17714d6037c0238ad5005629042268453089e2c345ae823b02ae06ec59c80c7000108460388b250056290456a804f0bb22dbc1248b5908ee0842124c17714d6037c02380ef146228b4231830902e20b8c19a8359072d05de06f804700e22c9456a802b148205dc5ac8477049219ec5ae844f16ae0c142b682df0b921242124c071164a00ac520817716b211dc56a82f105be17645b7804f0423250c5a18071164a037c125810b15f105de23180df008e05c418d80df08c6011c18482e3073605c4077809102eb0d3c1a3416d804a0bec02a40df95c600ac5208b4300e22c940128ad5009e08440bb8b53019201bc2ed85d9171a2dbc06f863d167209245ac818502ea2d1c017816d14d509260158a41004a013c064806f0bbe038c2ed85c301de11f40bc8b0d045a052c137844d08ba158c29f8b4681bf2b540158a41009e2b8c012817716a6032403785db171a10b45ab830101be05d45ac802b14822b540bb8b5301920c245ab84290f3d05d60158a4115c600945a18ad5009e05dc5a980c900de177c07185db0b8608440188b0d0092115c112824904dd05b62ed85c3171a00ac520802502da1134232817505fa2d620b6c0410bbe038c0ab822502f205b4137421183da0684571802b148201c4592802515aa013c064806f0bba0f2410c8b3903a608420a3c22d028d07b65a98177869e03ba0b7c26700dd037e02a8b4680e30b945ac8ad501be2ce4077848700e22d1c5a181ed08c60cdc116822f15c62d741ce804706120b8a038c2e516b22b5406f8b3901de121c5a1816f161a0cdc0158a4100522b5402780df1672031c1728b5902ee01c42ed85c302de2c3422e802d14d60b945ac835508ba07b21aac225005629040148ad5009e037c59c80c705ca2d640bb80710bb6170c5c682d705aa0e1c1928b5700aa2b8c01f816f161a0d2c0d0864f01f10cde0158a41004e031c027806f0bb6170c0d58b5d08c2177c071814b08ba2d1c184849d0ac609ba197c4250b190b9606f82e482eb05d40198b0c85cb13cc59c4175889a11c42378175168d09160158001148107ce229802c81bf037c0b98b5881bf03bc56a802b1482037c0f9802b1482013c0b58b0d004e01d206fc0df02d62c3206fc0ef0056290406f81f386060d3c5a940df81de07cc0158a41090e114c01385db0b86052c1128b4303562d740188ae313e601a41ac80df09b20b042c640df88761114077835506b20d3c247802b146228b45ab8575048a0bbc18b8047072e0b94296840f07ea037c1c2424581de))) (q (q (ReplayFast.packedGroup 6 0x11c41d5402b8062286c0018005143e00f401589b90182012a01ec00300f6001450f8031143600ac4dc8085008e27fc001804d134601542ec803d016d0156001804d00dd014e1a78204807b078401e403f80ca275a018c00300d200fc50689ff005e268c0188003051e0a1c03289d703fe074c0638776807f000c01f804b80be268a01fc03f13fe011e0348002807f000c01f804380ce27b201fc031144200cc001804d1432092c0b18179144500ce018800313ea1174014804d001a047451080750bb62e342e182d700aa052c1c389e9044a03e2018c02f0716268a017c05f000500b6002832a8007000c5118005143e0d3c2708a248057010c19d859c800700bc0028a1f000607f450d8029005a283401889e9005627d422e8a190066185c13380ef030500f61a78a24806300b4147811d04fe047c01f803108b20712018c11f014900b60028a1f03fa286c014817913ea28640168617099a08640028a1f03fa286c22e811f00a60292016c45d023e0d2c01981a113d200fc0524003800a287c4dc800306a20d3c4eb8a25010a00b44d180c1009e05cc05c89fe805f268c016c17d0475001600289b9005a0d84147827f006200bc023817d14460bfc510402f823e047400289b90096010c023805f003e0c2c01e89d7005a0d84147827f0dd600bc36081c5016a084c3864047800a26e40258043007a275c01689f5131604544d180270192013c03189ff1432011c03985db0bb207742e18b6f144606ac03c866d145215dc5164063823a047c09d8069003d014e01f89e902da2882025c36107ce0fcc1a18a1b007a275c01689f5000a26e4017859d034200dc4d180c905ee013c22e803509ae0d2a01ec00513720d8401e8a0d005e047c0328213017d00f6016800513720d84147827f040e00c60e2802f87e60f9c08f80a9014a010c1a1402d800a26e408e811f0272010400f804d005a00bc4ff8005137201041b083f307ce047c02f806500ce268c4eb89ed019200c450d8343005202ac0dd8a0d03a601cc2ec8b6f089a057a018c06700ca017c4d1804d13ae03244f6802d005e27fc0188a2308ee13f450c403193da275c4ff828f050e0a341848179141a07fc50c825f03a6092c478402d808e017c016402f80d200b600289b90057010422d4005812200ac4eb8005009600b44ff806302d6000a016c0050056275c048802d144601940bc8002805b00c44d180cf0046014c03985db171a001401589d7023a047c0178a1b00ca2762002c0311346008c067802b131604544fa802d14460c0c01e89ff00a6138c039810b000900f601589d70122047c031800303e202fa016c9f5005a286c025828f012209fc0e5803c809700c4023c301134500f601889a3019e0d841f983e701220d1c18482ca805b00c44d18023019e0bdc016835b141a19740b985e313fe014c03940318056275c048805b0876000c0fb8a2509c6012a015c02b13460d841f983e701220d1c147811d04fe047c02f80030062286c19480db007a011c00f803b0395036e01589a3062210b2023c36107e60f9c04883470056268c0188a1b00be000c0628047009705f4511404785ea0b2a01ec72b02fa0bd4511403180be00f416a830b087a0b82015c23b143200ac011811d060205ac0b982df13ea288c2ed8453171a170c0a5835b035600c41128a1b145227a4023839d01f100ae18082df09b60214062804f13fe00ac4f6813700460b7c2ed85d9171a170c05b81d3141a11344a185f9086a288c02580db13d228640b8817913e905c61b083f307ce02441a3835b0356286c0bb804702e111361258a18885b13c4511402b93fe008c027830105be176c2ec8b8d085a2dbc4a18247005510b6216847708f6288c5168489061219c450d430186022882015c04f023a019c08483b7005601e450c40b983c211e405c40b7826e17a45b7816102be02dc21a80fd0015110620f81308877047c02d80be865b2d7c3a44315862a0cb406080c513390cb64c680c9136d0c564c789ab019e274a16ac11d023e00f400f42cb8f361d0404e8766805b0bdc01642c98a1a166a016c02d17120d6a11dc27f050e0b1a0ebc09d0ec107562a9858c82eb08ec07c416f893e15920a4c13902760602024c4690091051e24f8baa80930ce417040398a32166a001c175028e28344d98003140a00f44cb804913e2008450580390602281c1a889cb009e03040b74039807a265c02489f1004207540a44003828e26cc50681750042115401c81ad13e200ec022899713c6282c17d816d0cba178c001403987ce0fcc1658349028e26cc506832d02ea09fc14781c9007201144f182cb07ce0fc40eb8a0a80730f9c1f982cb0692051c4d98a0d065a05d4010827f051e072401c899713e20cb422a81490c2e133416a82fb141500e64f8803913c60b241168a02859309fc146831483070d444eb414789de05d40a3807f1345051e277827f051e07240ba8147143626e4010818313ea01141648a2308760d742728a24887713bc13f828f039205d40a38a1b004226e40c189f5008a0b2451182fd13d2275c027802514410b2650d82c907170bec51042c98882176c5c689e914360f9c1f88a21073e0b241c58329143e0c3445a809d1021060e016861704ce000c07782f70875051e4dc8021009200f4023818313ea268c4f481470883) (ReplayFast.packedGroup 6 0x83428183d9101a058425485b90d3e20cc169852102d501d60fb830111b20af418086ff0b72235c28f851100650146028807483ef0c04106838b079a07dc1868835130a222c1338383053202d4124430d879a083418683d9831a025c05b83d18c02186432843cd91b20eae2d788da874b060c0d743a38b4614bc2be41cb924a1fec44d81cb08120a7425483078c0a0c1a1cec2bd058d0bce179892487170acc15a888c8707236404b883484c7212404b87dc83ef17b45b581f704c626120fbc5ef0bfa17b45b581cf026e07da1aec6010c3206ca1adc09714850d2e299834986ee012620e80488653133c194434796c203621a0c5c7001a16a219ec2bb058d09ae13582c686770aec10a82c68657121c26c4105884a2eac2c684cf02090ca626983e8864f0a9429284b50b310c762d9892286272234188c5b311110c2e26587fa82470264091430186020aec185430f924e16b4491430b86020ae44f9830a861b16bc41b41718702150c288817086170c2c1808283054a05340bf823d822208f2185c2c306010c26245857c860f1a941694303821e05fa180c219054a0b1a067ca391486033c55440c5947228d40628a3c811b02342e381c885ff086c2e042f7898a0d62019c425007e00cc5d542f58b72248a179c5af124d0bc62d7894685df147c174c4970afd0b7e10f854b04c107e62628baa806f00dc0e141e1816a04dc26581e10c19060605a80df026225e420981f880bb06240c0805d02d10b5e2ac842e85ab132c1aa42cb924604dc444428f80620e44460428d9092012c43d426796d6098e09b888a84bb012c4b842558a5e13142d142518a960f942cd42498c52035c2768352828f090c120846b0506051c25f419f86d225720afc8d1083a057a0b1c19f02c500ee1b48401007505865b580b502c20f64098415182a2090a123c0e701ee04940908405012e232a11cc193098e07a2109c901016a21b2102c49b0afd07fe1f083ef069107f60d78141048507e62a4858c82ab0a940aa851f047d058608c8b6b0c6205843234137883e04da0fbc8db016e20da0f8c54b065d07b63288848836312a40c681b083c318d40f541c183821fea0efc7dd016a1fea0eec1550a3e090a0edcb7b0c19074e25282d2839f212405b87dc8397226c05b87fa82f305e445941c7829a06020e0c7dd01be20aa0dfc3cd081204c43ee41bb84ea076c12a41ab856604c206fc0b50566037a0c1c6190c0105e605b880c82ef1fec018890a8217102c085415f916623440af884882eb0a2c13e823e82e7020c0c44171844214020b6c6ff089500261108511001105ae201882482c70c84251416183c6094409541058aae04120afc0ff025d055e1108290826f02d4098411b904a00c44ab4115924602d4444410b85b20d0a084c2d9074504162aa844a81df066c18e40df883a04c206ec37304b9036e16c868c817303fc20e812e816f10241c840ab8a8a153c2254085810605340c4407988420d7a03bc2b3038d01ce1e8832680df0b04131406987060412033c11b01b901962c2860680c7161427c405f8532014a021c2a70085010614e8040807f109401f402388d6008a02ac2bd03de27342c64053880e10c2026c1650bcd012e20283908063101c0184049837e04ba023c20f0ca5011615f81ec8087146c2cc40418812049a01fc4d30a8e169201ec36901ad00ee06b85ed0bde2dac3248249026100d625c80e08067133c22540318132049a017c5470cad008e02081c102ad0086205800586360222001c005134a000c0114005869e000c4d084f11339000e11d8173051e0a1c001835100a60004001830d1332117c240849d0ac626541a8898f00ae0d3c4d2847903c205843108627000a019c24481f913520e9c1268686800b26540018351131e00041a789a503c2015c23c81610c3a170c11d830d133212040bc899308be12741f68287051a0fc44c8825f04961fd43ba8005001a00840fc81ab134e00b62bb83b8800b000401680051336263404b80308007000c1ae89a509ce2672001c995131e015c00083ed07e60d7c24f802f039e08ec0bc8993006626644cf800302be01e412589a909122642001c98f133a000430e861f0bd6000c4cd8341062a276c4c6400385e6000a019c00105e20c2417482e7133600cc001861c806704740af8247021226441258998805f00bc184899b133e0bc4000849f133a120422f823b02f2126c4c9899901be269c001861d00f226a427d844b0ae610a43974003806a2e342e181df00620c940d08002805f1204000849f09b2167c017845f093a0bbc2b18549074e26644d4824d00f20e942194031806a11741a5402f802e120422f849f09b2112c174849d07da0a1c11c402d86260122015c3ed050e2eaa014c43900ed0096186835e804713844d04005867a1672001c45f097d00060018005143e000418789a28003008c50d80330046286c00182f1000a287c012803b008a268c4f4830d1442288c32680290cba178c0004029804a00ec4d180411372030401689d6804b000c0028a1f004a0c3451140258006009404189a2804b008c50d84510272000c178811d023e00a400f8a21009a00944f480750bb62e3416b8643070e05d45144023800a287c1838003800600fc00180430062286c001800d000a287c015802f1346009c01189f51372)) (q (ReplayFast.packedGroup 6 0x45c2fe862b0b82048411581ae808b018c46c888b106a0e0c03a8925175e261446c8075124a01144a2841f042e0aec14c85b313020b1c13e827f0502024c304860b0bfa174c018825d072225941e7802112f203fc29d83ac81270adc20f8731059602e409780af12f203ec10184c509aa1344049852f0a86168c22586ab092e17f42bf851d04b9024e210857d0772125c1c08246808b0adc20f821705760594022860f0d5a0b1c13d827d04c209541004075841e0a640c680b50566036c5b5863102c2037c165813103d225144bc89850826131415c82d680c7018c19b8074809b126c0c34045842e0adc20f82cb025e02bc07d804d008901d63f7820f0952002440382970fba046436d86d70b021fec0ef818d05660c3403a880d043a058413b85c1070a084434f860f0c6605140a18093037e04ac11c81e305a603f40fe4075884a019c076406380c602dc1214063816e041c44d83cd041a01d415e8849016a002445588b3043a0abc38086fd053a102408b858105ee0f240af88d10c12183430785fd0d42170431a804116e606440c981e7012a03a40ae815b0b9a018c28485050be5018e16984a70be614dc1bc8062820f02dc1e6812d00e902de08381b9175e02dc0f68180816f0af405b85fb16d60f240b581ed123602e442b41b9861a06e4179821705760b1c13f828105fe0bc4113809705d1089e05b85fb16d602e40f882ff043a17fc31d8097053a0c842d78973041e00840548a5683e316bc4bd410783e2041a026c28b009907c609681ed175e0602096c2c103e1041e05b85fb061a06e417982bf16d6085c163827b04fa013402280fb015e04b4165841d020e25ea0d1c1a30c8d05e62fd86010c8e18640bc415984c205640f2417984ea089c0d7416b91ee20340b5817883fb14140fe42e98952083c174822f06010cf62d68936866f16bc5d7883683d7107c1d141e783d609cc0f343358392062c2e04329820e1084316432181d60ed2189c4610a590c3e28e857e860f0a5420280eb024902e615780b8860b11fc2b04301812e02dc2c8835c84af03fc20e8257060a04ba17fc0090b5e24ea17ac51d08950ba6204829d060e010216fc01b0022029a16ac2e706e90b2e15b8440853712a4000428f86d2026c06c4243975e0eaa004c009042e090a137c2d9174106760ce838e84cf2ca457f81ad14ad098e29d85a2848f134426a844a84870024120c29f067907de41985ad106d055e2c5815683970a9c19b40cf88162312064c1cb0fde026446040c5818a033c06080c914b1072e04b85ca807712ac01d414b88d608fa01dc09b0075051e2658a268247026c01e40bb86be0c8413740878596260a037c30f1249019e1608356804f02d4013404f8372222a013c2d5026d002e26283548013002c3fd83010fde082400482a700de02b42cc859b104a12941ef840f103a026c02781ef093e12fc0a9823f043e20341568026809f002c004806f054e166c207881d06021fbc04d8599094a02b441287fb041220dc15a8027804e1f72014ca65093e00a426c400b8602002c1068009054e01bc05685990b3612941ef83f7081e06c446083690132013c46d814701ce048c30085f101ae02d4424404f81320c0405688cb056a2124013c0b50075002e180889b041e025c14c87150e220024153806f044a02b42cc859b122612941fb840f0096242c2fd860106d217c430c864b008e0cc406c81f5036a06cc1ed8087009e009c16782750282090c11f80e7043e23dc0a586110bd2002c05d80fd00cd06c614c8097041206340e58151830606d2004c1f700121fec18087ef041220d403787dd03be10941598119057a0a7c2c0829b031a07e40f78629098a06c40f481410c660bfc11f40f381e605420fec15d02b60cd2004c009030208340fb82bd00de09040c681fd07b2222c05a81f884830c0403a88d882db10945d584cf09a605b20c0c2f51249002614f811700de0c040fb82bd00120b1c10382e9048e098c14c818d048207f410d821f03020ab4159886a83032dac32385810302222a131c6ff0065091e0048713006507de0fb82f283fb025c14c83010bf618a412381fc8483025c14c8301047e09040a083a5048d097605b825c83db02dc0b5c209031a025c1e840758b72235a037c06f00ea05ac0f682630dda0702131c2bd031a0824293829f016a07e413186d90381098e31485fb0532025c0e581b50493129407041f985662dac318813103d2104c0fc41ed80ea05ac293851b07160c4c0f680b5031a082414c8097049225cc202804b0ca617ec30086310c3207a426f81b4849304dc30485fd009616cc4b741ed906e073e2d9883283970a64025811a82d7146c389816b03830ca41ac416b924616cc49340758a4a1454293851b053e0c043f786ff1092226c46b88cb016a0acc202820d0b66236c15e80750262182430685fd0c6a109415e8bab00aa131407081e904e20a3a03ac41306522eaa037c5030602072c10681f7057a01d40c6806f1116098c0e7818303d901be1808503039606340fb820d016a0acc0b5883507060a6406d8b6b02c2037c4a28979043e01ba06dc2990bda17ec31480d700960e44018835306c20dbc4b883f712ca129406d894e82d70acc05a818d041a05ac10f806f07b207042dc860d106618d416f815903c505ae14d82b3031a) (ReplayFast.packedGroup 6 0x7ac2d1849b049a0dd4593400780520014004800710c623a415981370c1217f400482a9006a24c4013c03104e208340134007805200140038857056e0a5408b858300520aa40d08219007600d401c88f7121605dc489821d080e02642fd86010bfe175c07582770be2192c31d88f716d602e448d82b7083e04bc07e80fb059602cc05886a7043a00e4489890b0e2a1c441b4802d01b213a427785a3066207d429c853506320b3c0ca402d80d600b425281f5059a0b44028402d88420ecc2cc80e907c200b2003c38b0552086401d80350072013c2fd8b6b026e001a027c295060e046a003c2a9007200d414a800910d621d443d820d0996087404c803106d203ac30085ff0be218ec06b80d900d603b424d800706ea041c10940418836098a002c029000a01040de8984808301bc0208009067a24e2020c0930716045c14a81bd1302222c1508219083e04dc304860b0c1e16ac356804100762512020c583043a09a429885c10376168a002c029009e261441b8927111a08641c580c905e2036c10c8041012208ec004893b052a00c44b3830712e6102c2048b7301ce0a84493888d058e0a1414481c9094a001430486a105a6140c18d8089074215ec031857e800b102c06f800512f5036e004893b041a02d42fd86010bfe18145b586310be218ec35280df025625ec06d8967013200f206dc2a1043a102414a82c7050e0a2401089730a160c84169824b09ba079a027c009009e0bfc49c404f80520bcc064804f0b5e20d2027c29501b60e2c02781370c1217f401885af12c9036e10c82a1058e0a2414381210716013c09b860f0d5a083418381330716013c09b8609083e160c09180db128a0784265824d0b45036e350829508122dcc06d823103a5048e0108122826716bc4b841238716013c09b860b0b5602d4091894512f2132c099412385e207c410e824482430e2c2fd8b6b026e013a08ac587081a0dec0e64107859a2caa076c2a901d2061c0c484af00460cac52d40e98b32140c11b814113e60612071c2a90069036e08b82970bfa01045b9809104520cd201cc40d0071035613a821b02b103261508219007502de21c84d8812707dc41a4087808a00ba031c49506fa1582022c40f00c500a60148045054601d615d8b8a80530114014889b109202d410680930fde01d404388da8127002445587ef052a0324460803106d22d8a043c2bd05460024455840f01c2166c25980870c1217f418388cb0a2605b2043c2b3016a037c09888d1082607540b6407591360acc00488ab052a04dc30485fd00620c1c46088cb081e16cc46b85190546166a031c4b30a2e165a02ac40f01c2166c25684b30d1d00ee15c82c680530114151820f00521f7436c87fb03be06340138837057a07e421285ed1756163409184d3099e2074207806c8053025c14c804505460024014886311d202d40c6802712760af40fc80750c520d4a013c2b3004d00a614c80450546018c389802900760af4043860100960e440bb891307ee03842cd84b30a26109402a408781261c4c04b82990b0e17c430c85d5036a062c2128bab0b1a131426984cf00da0f9c207840d0522242c48984ff06d2048c0f9844b172e240408a80658a2e081201dc0450546249c01d804b0722244c1fb859b0a320c7201dc097022e249c2c18857056e02dc0c782750c02192c30c85f10bf6011406a80b301621c5438882a3012606cc0a08145028608bc01d890b080e0da4147833103ea0f6c2d9841f056e17ec5b5812f010e1a1403286010baa17ec35385a309ee11d417e849080cb13242d08065086d021e32285a701fa09b201dc927063a0a8c07084b3095a103c2cd8857124e107c15b8b6b025e03ec35387130a1a112c01d85a30a5e093c47b816704c900ee24a84e701b201ac18481848053018c3898857012e0a6402282a300520af401d8273055e23dc04981b50c5e175c0bb80e10966041201dc71310ae025c14c84251756163426984cf0a5e01b41fb840f081a0e4448589130bf618042ff84ab06d203ac01d86670c32192c31d8331036a07d41eb83db04ea08d42838389022a0f241d4891a8053018c42b80450546249c06a802900960e4448983f7124e166c28c85b3022900a604b8857124e0adc15185fb0c0217fc5b586190c76036c2d9808701c602a448584ab0052298a071c299081e03842cd84a50a0614640da891304ea03ac11a40db8bf62dac42b8927056e025c06d80a912160da42d984e114be021c530849b06e9036e20789270bfe18ec30086190bf62dac42b82b7012e0a64070859b094a140c0da8275046a03ac48985190b66021a06ac097056e107c38982990262182430685fd0be2012c1c881770242035406b891307ee0c6c073806b06c20dbc48082d904de04241a1831706fa148c25684810895018e022806305460af42128bab0b1a131426984cf01c6036c15986ed00da0fdc207804706d221d2071c0b50dda01b4207840d10ea12ac0d84063831a025c1c580630bde1824071888d016a037c06b897b06de0b9c4a840e3831a0e2c0318609012e0a6402282a3026e038c146840d0b66166c28c808681c70a8c3008619036a129425580e110e9036e0c680e300c7025c2fe806307a60e4205bc29302f102561a9818300a5024e25284ab01c2242a03ac4a50956038449840638532)))) (q (q (q (ReplayFast.packedGroup 6 0x1e603582bb002e006c05f811905720aac0d180e9032a069403c80b30d8e16d43624079843a160c3048079029103a608c81a300d60aec00b801b017e0ae400880a5032a03a437b86bd02ee1b520cac0110036029437a86bb0da605de10480b506b503a62c1811900d60aac10e80e90c1202cc36486b50162065436140e980d60ae415580e900f202c40bb41a380d60aec00d858305720aac008801d02721bcc38c87090e161ae4149821d034e02c438780f90da20294025809701d6068a0d3c2bb0e2e16d438940e98e4e1c14074871e834b1c942da8722834717ec52381a31491065610e81190526160c0c680790c8e18242fd80b3060e1ac20bbc06b05760af438386f50dc61bcc37d86cf060e17ec5b580b30d69052638185b50dfd01ae0358281058d01ae09e813f00d60a8c0f0406b83d2065414f80ed00d605dc0f281a50292126c25486df0d921cc4396809707960db41078346834b10f422481390a5206940d481eb034e079c52741eb894a04e40f38266835304e40d681a915fe079e2c8856b0e6906960d281ad03522c120f2c011003602920d2ca53034e29720cac13d027e07820bbc1770d9216f4362417784762df407681e50022006c052829f027604fc09c81e7021e04440ca81a514a229545318a4d02ee292a0d2c13b027207a40d2809715fa2c1c573824b0da907a638285bd0dfd079e223843d09790796223843d097a0a7c09c813b02fe2ca45898b03027e0444087819515ba2bbc0bbc22d02ed078e09e813f0542078611d8290825f12e4154812e83bf1b7c2d786e0831704ec09f818a83b3004400d80a501c60b7a0eac9ad045a26ba0e9c13b0272074c11689eb049627ba0e9c9e1049627720e8c6e7016a1c22080c6dd012e1c0a068c07f029e05fa062c5270201030e06280c301a228ec0668a448027026c04c87f2801b004c00680a6839f0ef41a541cd837616320e2c419018d054604b81510795064e20280eb032506fe00286c48103109412c407d810201f400f41bd8b360f7c1f3858d16fa00ba027c2a9009e03645c784af089506ee24181fb171d06e624f84850895028e20c80a3085502562af80950ab506ce23b84c283630af40d7407380e60f72033c29900cd06be15182c683570eec0b3c167060d068607f834882db0d940b6419d8c9619da0cac30304bd027e04f842a83270c1c16e839283230af41e4418f881e072a06bc21d04d214cc06b418b8572097a0a3c4d9028d0626296857e830b0a8c207859a830310e421f84be816f127c05b84ba82f30af42c6417784961c720b6c36b06e21e6a0b5c2a104d5059e334842a82c70a8c2cc4161843e0d3209bc3ff026e057e2df8748826f0ffc1fc8743016204da092c2950249036615480d8817b02f40ce415d89a2058a0adc81b077620620acc2af056e23f20a2c3b10399034e20b8419082a221a065c41708321d7a063c0b50355030e06280c70186032c51b40d181a603445194143922e0eec48f4141910a0eec43f4061965a0184562412f827204ba09bc3fd07fe1d2a099c3ff0ca504be09e81c482570fec1fc87a682470ffc1fd83f91031048609c89c281db04e4076411b87fa0ffc1fd8820820f0ff41fd87ae801f003c00680be81fb0ff41ff83f9104d03b609d817e8147027c09740958b12087c330409387d61ed41e3879c80c3031c0658a3e80b7018402d8112811f05340bf4087860e01be29e80b880db143c17a403f807e109403684ad011d01b602a808704f21632033c09d09560252029c093084a07bc26984cf175e00143bf80530f2a1e2415e858d0eb21b143a38ba5052a1db40c6820b00ce1f14151806d081e10343d587b3013a12ac0a8812880cf082c0c6829502320ab410e8581081212a432383850bf61a7c037823316e5014e3c482bd0b1a096c03387bb0f861d1c5d2876d01460a5436282a300da0fdc207840d0f561ecc029850701d60b745bb40a38b721f12049c0a3012600143e387890b5e1f1415182c705761dfc26587590e8e03f414a877f083e04643ca821d0562160c01c87b3060e17ec5b586a70c8e0b2c09785a303a2076412789f3161d028e049800500760a8c0764093800a1f1c3ac841f023208643b682170efe063415a84cb0f120a4c2c1820701261e5410e82770b8a170430786af0c66168c05181e4812700143e3809301fb16cc3e14093840e00143e382170efe1e2410c876d0526132c0c687590232107c15c809301fa0a8c01c87b3060e1d1a049c2b50b0617ec2fe80930c8d03f600280ed8f8e16bc3e240e9843a01e206dc2bd065d0066014844a802b006400a80be81b312d428b859881af0abc12b40d58a420d32020c2b1008103264e0866281670ad409b40b1854600e2051c253025d024e35586330b4614bc06a4079831a0a4c2e0406f852e0b4a031c4950af9014616a8078806b053c01a404f85520b22014c01b002e02fa002c005005200f61508219073900d605181c2805b0f7c4f34005800a00a4013c2a100e900160028927111a02d441b800912760a540168967013200c430085f1000f083401e4005800e073c003831d000e00140148035071604dc30485fd01c6009c2d98962806b001c188402d800a038c0144007800a00a400387fb07161f741548219007600d4406881d0ff604dc30786ad083e0c2c10681e106d2) (ReplayFast.packedGroup 6 0x108402e8495174e0344053832307ea0ec41d781b680bb15f42bf818908de01720e0c599038215ea02cc10b00b215ea0f2c57d03ca15fa0f6c5b7120900e605b803883d70bac0e6409f8832027c0e241898cbe06220f4c5bd1291079e2de85b712ed0796237810a83c716f42db820d125907860ed81c9016e12ec222803883bf042c2be41db839211ac0e141b78af615f40db83330625066e1c684d9039a066a0b3c3ff0786059a0ecc2eb03b1031620680c483b305dc02141d58b6e21e2042c49b0109074e3ec83c30fa906fe15483e10702166c0df8b8e83a3119424e41cf8b6e1ee20ccc92f102e03ac4a640a183320284001419b8336072209ac3e1026900462518010839b12dc25880108333066400141c18a8605da0ccc199063d06fe25a852a837716f42df87c8835b16fc3ad41a98b7a16fc44741a78b6e16f444941a5834a22442dd8892834b16c42da888e829316dc2de87cc825f04bc0d48baf025e04e4071811d034a05240d685bf0832257c07a891c834b16fc416412f82720a8c19d811d027206ec0c580d3025e038c0a481a701ea06920ddc139036b03640da41b9811206a20dac2bd006506b62df8882835316fc2db897c834f16dc4b041a58b6e24820d1c5bf1239006e00d857a833f14f40e2419d81b200720cbc3fb07860b34215819d03e9064e04d84ab036905de25a84af002104e608e813902ee064c10788d2832b08341078898827305dc4bc813902ee25e408e8193175e0dc4469891f032a04cc4174195816a2212093c295024d020e1b38082832705dc4bc85b7007a25fa0c5c5b7106105f629e83ca82ef006408e415782ae026c04c87ec82af22fc04b881a82930dc40cf41478bda17bc0fc85fd04e200c209fc215048102560ab8094827b16dc46a41398b6e25fa097c5b7110d047e2de897e823b1eec09c812f0f820af408f87bf023a0364019c425006504763b587bb023a04e62df87bc823b04bc3e0811d0e8a04bc3e0811f0f7e019c01f87a8825f16dc3dd411f8b7a1eea019c58d0a8200ca08ecbaf0ef9020615e8081024200ca085c54d0a86004206ec31b01b9005e205801681570dcc0854089884a02aa00bc31b01120dec08f811d05da005c00182db073d045e2838192820b0a7c2b34101854e146c12840f58132031c05a820d03b503a60a6805c817f105c20c888081770af4151840f0175015602a89510b7a255202ac5b70b5e253a000c00100a902ee00080e881570004080407d800201f2052c001037101b600081ba809f0004027403f800200fa02cc00100d900e600080ba80670004019402f8002070200fc00102090076000802e803700040554017800203d2008c0010895000e00f80018002005c008801b003a0a84053812f073a000a00ec001027a04e434e80168007007439985af0e6100060df8003003a2ebc10c8000803b16f42db87368003000c1628059017e0b0c00e84470886004400d80a503be13640008b7d00721c1439b8097099626ea01cc01d003316f40024001800610f422384bd0022006c052801d088611240008019007212a40f440bf8e321c6c2d8871280b30b1400e8003088e110c21e80110892006c05f80a5003200e402c86f3097a0a6a02cc2c5017e112421e844708860064008801b014a0074001820703d200e4223843d02720f6436680b5138a26ac0d684bd000100e638c87050dbe1bbc04b80b51355007616182c500061b242238443087a085c10c86b9097a1ad42548001017e2df40a386ca80070b0c16281170006161c09f813916fa007402c823f0a4e1b1c3618a15078a1b1200ec58716fa045c00186b10022007435d80390d8603e407589e48073000c01c8148822f000c3588587042e0a8c10c86b916fa1acc35a83e70566063414c859b02ee045c28c8148822f1aec35881170022007409c86c301f20c1c07589890bf60e644ef4177800601640a4c6c70b7e1b1202ac2a300a904ee20280eb0725048624b830e80e30bec038410d8aa20ca2035c2af00d50166153805881df12c407740bb884202ea082c2c10209040615182bd01d307340f740db841202ca024c049018314bc06d40bf827a04fc2c482bd0521016609f813906fd000e2c3800300b208640f14083813202ca02cc2c303b202fa014c20d0165000e008801b014a02fc10b80bf0586161c1518b7d021a081c0df843d027600440018111021e05f404180e9031600a402c856301620b8c1a28361018204040e986f50da60744099410193f2279450b8a1113922852060c6d5012e1bda02cc5bf020100a60148139136a26ac0ea81d0800700a415180e1094a103c2cd8003062a048419c8373088610f4008801d027212742b180b10a3615dc07c8149018227544e289d1137e273c17d8058829304ec09c89b5136226f40ea8196821b161c223843d002e0a8c1618b7d07ce12fc1d94077883201da076c295006103a609f81390c4902fe09e81390546070c00b40b3838a02d40ed407986ee064a035c0ff039d005e0768017027201ac13c813f0479005e00b806b057a16bc2de8732802f01ac00b82bb0dca1b8c373818d05260ae437482ab043a0af437885830d661bb436681170c060f2a00bc06b05760ae415e813b002e04e400d80790e421c1c394871b01da02fc36580b504122a2c5488aa5049629f4116810d14e1)) (q (ReplayFast.packedGroup 6 0xdc415780ff07f20eec05140cf8322216c41f88550fa21d44058841507fe0e444298371019d05de058810111e904d63ff80b10fed04ae3ff81010fe9007628d81cb020e010c06c83df050612bc09a801d0af211f42d240d186c6065a02fc0d1009e017c05685bf122a0eec1e1891d020b0b9c481405f8832017c06480e507fe16fc48e878106e210ac339867516d617f405c8177020a23e202fc419018a05fc06480e5084602ec001812b06ca10ac33a85fd00be16fc44e417f87fe0fe43fb417b825a23ea0bbc7fd079622720b8c669079505b61ff816c813716dc04d416f8b6e202a067c3bb019d05b61b8804682d716fc41c405d815e15fc02e802482d3103c0e5802c82c3103c07181cb014d0566104814e82ab0db42154035894a00d206ac2a501a905461dd842a829f063401a40d58a4203540b0857f0af60884182406d85de00ca015c3e707da01b401540f1844603c4172414d85320e6a0a3c59b171e119c00f406d80da163200dc51b003505160b881d8826b0f8425781770b2a0674280411786ee0ef408b4041808202e2098c2cd14cd04be05a820d0132051c003412b8b7e243208fc5bf12bd046e1b8877880971eb44ac88c30096207a08ac5b70e9902762db809c82272ebc02741118b6e047a020c60f0d5a0102087c74300be1da2083c2a50b12146c02180d9095e06f2082c327003d03ee48f891101622472046c5bf10ed0186046806081f316dc0f440a58b6e0292053c5b7014d03be2db877081d316dc41e408d8b3e16d404640e58b7e1ff2068c5bf10b1033e3348014819b16dc2de892c819316fc2db892a818716fc49940b78b7e212a053c5bf11bd029600c88e08143019c427409d8b7e20ea04dc5bf1279024e2de896c811f16f42df88dc81170d8c0b3407f823602c4091400f86ce003a03dc07b0132026c3f2407b83ae1cea009c0130e9a02743b84057841e064a028c2b9020900ee001812e806b0a640a8401587fe10aa008c2a70a4a1662006c3fb0bde17c4324867706620f5c2154003854201d40018ba5050e0af4006811500290036008800d174a0af406582ab026e000c05781bb035a038c0988b6b0ce60b9c049816d085500465d282bd050a003400182190542052407183410392070c25781e5092a0174008402d8b7e16dc3e54015801a0522001c2e7001a000c07181bb0006003407181910291000e150821900760034016801500fe01ec0878111058e0a0c14282bd01ca000c1c7808b05d601442f2838d0aba029409a8b8f0375005601682a1043200ec00a402d82da0dd41508219001a06441638283050a15a4016803500f6043c08880e500060e3c04580510bca0e3405281490162073c1e18b2d09de2d2a016c00d02da06442b48375005a02c40a4402d843200340c882a1058e023c03882ab050a00ec0e783c3014603ec01682eb00ae07840bb838d0021023e09580b1020d01c62db875e801f0d943d8400d804e0034071803d001e0b9c18d84210542086416382870512033c07e81a500aa00dc1b683c3011e027c038408f8b6a16ec4aa892d078e027a006c00d072e003c2df8371011a10642db892b12d603d441d408d8b6e2242038c92b0b6224a2034c09f02b2028a027c5bf009d01862df889080b716fc02d405d893e11f426c405b8b7a254a006c2a104320b1c15e800d08fa003c2f282e70939003615082190076086401e8421001e17941c6868b001a071c0c3810f0c5a0ee40df8038801b121c0b78ba7001a015e15081c9050a2e9201bc5bf006d013e2de8928807316fc2de85b7130d00de2de8974806b053c01b401593e60052016c9f30226034404780c8802b00542408186802b061c0e8817e801f0a8419d800e8023036402783e3038214342ca8010801f00541508219058e0a1400780d901c6064424d849506ea05b4027802d068207242578595021615ea016c04f01b2038c058802d071a02940b5817b00c2109c2db80350043205c1e18828802b003c05880e304320a841638285007606441d3857d0cbe15340bb81c905ce00341a0837502da2e9c00a83b7022200845a48b3b16322bcc0d98ade8043109c2db84eb004200d601a83c3129607b407a886e806b256c44080f5123100860e980b5100100560618187001a05a2007c2e70432003c1ba82a1058e0a241438021050a00ec01a8015092e0d44176834f014203bc0858068802b15f4074805c801f0a8410c82c70512005400b816d050a064402d8341001e076c0e182e1007205ec02a81e300ae2cb202dc2a104320b1c1448421002a005c0b682eb050a00ec0c881e1001a2e9c06880a706460d7c2f280b705c205ac01c817b00c201540f1805796560bec51e403982da01540f18b2d165e0be4595401580720a8410c82c7050a00540b8814d03d62d9a00ac2190542015c00a82c7050a00e401a803b0322017407c8497092a016c17185c7011a070c0cd81cd02f6150c1b88071147e29a40668b2c80e3078c59b8b2b166628f456d85a105f6066202bc2a104320b1c1428039006a00ec0c886930bca0e3405289f305c605ac0a6805d0a5a05ec1b8806103c62cd45958aa9162228f402b807080730a8410c82c705120a1c14282830076064420880390682003c00a81db03862de407c818902f60514089403983c206dc0b8814d16ce055401c41b7801a) (ReplayFast.packedGroup 6 0x2941e585fd0cea069c20c802303ce033c02a82e702220dc400c40238026052401c8027014a0f2c2fe867507fe089408681110062015406e80930046085c08040338026069c20c83ff02920334063860916d617f433980ed0796049c183804b014a02440f3803b0062037402a4019882a0062018c41506da0efc215402587760ddc039842a80330eec0464013807a2ebc01b8019009206440968371002600943ed87f9007e036a012c3710162064420a8031021e1f3c3e8802508560a4c0c686750c56015c01f87d680630dc40588191006202c42c7817f018204d2018c03f0245004e01b8019054604b40248191006200cc0098854806702c40c88033119222640cf8306806710641b8858f03220af42b1816d011a02d407d803300ca011a018c37101621054018805b108a051c0b38503040a210a02dc41506e20f2c046860107761864429814d007e21c2018c41507fe02c4027805b077e01bc44b88b5006204a45c1406f81560f2c03788f480b710541ff809f011a053a00ccbaf009200641b88037032204e420a812d00b61f84426808d0102050202dc3710322020407e842502f214bc02d87ff02360acc084405b809e245c05588cc809300f45d78048809f10540d540498b7a00dc0c8811d009e02c409680490e721d443ab874f00ce01e43aa8503030901260588191023a016c3a1873b0e7e0eec1bb82b301fe012202dc05b0ed2021c3b2405b80b602e404386090bfa00fc050405b8eea019c01f8792809f064408e875d0e9604b40408797010e1eda01bc2bd174a2ebc02d812f00b6013c01b85bf06e203943f8820b0166022420780f2812f0dc404f405b975e013c01b8089081a103c02d80b70b7e216443e80f710ed016e1ff841900b616fc07981270bf62dac0e28915121a022c082405b80b6065402d815706e202cc0d1405b883200c40a5837101da17f433a801507760f0448a404f82be00dc0448baf081e16fc3c0876f00ce1eb201bc1bb0352044c01d8419175e013c0e2809703760dc45b586730c1217f40dd822507fe00540768307077e0f0401b805b01be16f44b441138352023e0478113037602be0e280b50566183431a82f7015d030606087f48247048c04f83bb02b601dc3f5414f912e021c44a4031818e14f401840db82ae036c3f6414b921a045c4834031852a00c405583071179051e3e78079108903061dd80c0828716fc432413b8b7a16dc49f41318b7e2022097c5bf0fbd04962de886680f30eec03c4011843e0a9c00885250295042641381a1101d03d62068146819f0fe4067400f864a003a073c36901e900ae13f802a8053089401440df85b2049409380e7012204bc084846701bd04be084826f06fa14a2095c2a30002011407084ad0926077a094c5470001047e2db886e8237209c1dd882e821f1f6c1dd87d882070f5409d4101893605ca078c10301e103de0948183029901360b2804c81e7196c19640df83fe2e82028c1cb07ce0f7c0c780430a36161c2bd857f092e19540f78181097e111425080510ac102ae0be80de8143043c3d340978b7a05aa049c31b015502360b8801480f70a7c03a402980760074005802900f610641b2808d0fda03d408e408d80ee047203dc01d001604e403d881b117e047c1058043094a053c08e407b831e103c0dc4029853e004e08e81390fb6083401d884700ce053c12488728017002c00e807b0006024c2db8365011a004c0144093857a064400185bf012604bc033876e8127057c03b87f0811b16dc3b880670e9901ee005801d011a01ec0d4408d811a01840a285b701421f8a046c191000602dc2df80670fbd002e046800b0039012e2db8092806b16dc2df896a8017000c01a800b018a025c02540c58b6e1ec204bc419018e18242fe83cb0b6e231a025c5b71045002e01a80030322002c062804b0bf62dac0e285bf0f59012e2df804a806b000c20c8097006a052406380a50c1217f41e580e98b7a03a201ac29f02c205a40c780e1031a082401a809c815f08243094097884602ec005c19100060acc20c81bb011e0e5c06380b5031a0824005408d811a064404b81d4811b02340308423017606a204bc18f00f706440d3406986da027a012c3ff07f21f6200ec01d00d2239c0128851083216f42db88ed11de02c4472817f07761dcc1b8842b0ce62dac05c812d11c501a6012801d032216dc477405f8776025a012c01d0b7e23aa00ec05f003a02bc2db807b07fe009442e892d008602c40c780d9028a12bc48c890f1242006c0078785077623f407f8068819f0f0c0aa40af8b1e0332051c3650235011e1dd83c311fd009603d80cd0086072c28d818f03020f7c1f185f5004a16dc3c2402586e2011c057835f06ea00942bf404787fe16dc02388a080f716dc400401d8b7a017c03d803b003a0af40c8817b10b61ffc3c18371055e03fc1ff80a3028603dc0ee803280f716f403d40c1855e025e07f80a280f7017c0c88563019e04ac1ff807b01f6025c06083910bf62dac05c817702f503063c180b10ef5025e44f80b1112d01ee02f80cf0256106404b80c102f604043ba83870086072c28d818f020203cc10280a911e60dc419f88f106ea01ec09840c187760abc07f80c10691025e0c8891f023a2264021851b031e025c25282051212034447f412b83221cec3fc812b026a))) (q (q (ReplayFast.packedGroup 5 0x27c19d801c802b005400b8023016200042db8934802b003c00b81b50045003e00b82a300ea0084000801d038a18242fe800f000205bc1e585b71161003e0108001003a071430485fd002e008c0588191001e22a41e58804801f0dc400e81c516d619cc20c8015007e003a00ac7e7114e0eec00a40238002026c5d78021002e1064000801d0046038c06180e70261008e0108001003a071430485fd00460f2c0984023800216fc4564021802e00042db878f004600042db878f0b7e1e2c01081b50ec5008600085b70f1e16fc3c5873d00ce00fc3c34017800204ec01e80010276008c000813b004202bc00b4023975e0072010c0010b7a22ba00bc0010b7a1e32009c0010ea5003e10480b500ee04cc4014001802e0a8c03a800f002e004c000809d0162008c01083710b6e0fe440087e31046027c03b83bb00761fca010c0010b6e005c009809d0162008c1fc800f10021f8c1b8809f00420eec095818a8047004c2db88288003003c00b8013004602c40008031004a16dc18385fd0cea0ffc0198371109e000c01d80d302a100ce18385fb16d60ffc0e280a31142013c01d4025802602fc012803301da17ec5b580c70b6e2202019c0130b6e256a018c013006200cc2db885d00ce21e2019c3cb0bfa19d42fd8b6b0832071406780a3003216dc009890505ce2482018c3cb0bf62dac00980bf004a031c0ac84ab10e1000600b802301620a8c00980e300020384022840f095a166c2818031006601e409e810b00c500ce00985b7119d00c600b82a3081e166c28180e1094a008c058800f02b20f2c2ff85fd072a19d401280790062033c1e181028063004c2db890502562482012c0130b6e2462011c00f002e0a8c00980c9004600d407685fb16d6071403040238026038407184a502b2029a007c017054601d40098017005a01c408a80b100460c1c2fe86750bfe0e542fd80eb026e046406580330062031401b803b009e00942c1800e806f004c0774031802600c408a40338026005c01680b1004600c406285b701ee1e12018c017002600b4058802305460004207859b0a0601e4175811c8047004c0e74017802603a40a48039034e10640198027014a0f2c2fd8b6b002e012c26080a9004603e405c813902ba0bac01881e701160b9c02a403182420162011c0130292005c02583670066009c05281a70832008c0f3808b0032015417381388047004c01c80330292009c05280bd079617f433a83ff01e20434088803100aa01f410b804c802f004c0a48033004e02941e585fd0cea17ec5b581a70832008c07c80b902720b9c02a80cf03ce005c14080748047004c0a48033004e) (ReplayFast.packedGroup 4 0xf8c1ef851b002e02b4000800b000604fc01d80d3003a16dc43c87e31102026406883bb023e003402e80068017003c03d8023002a003c000800b00a1008e00c801700c1008600c801700e10066007807b001e008400a801903960fdc000801d012e00540078019002e0084000801d0052063c05683bb0b6e0834414808312b50086007807b001e005400c8017031e03141b28015001e006400b8001001600740288327008612bc00d82b30052072c1fb80ad0b6e1ee402f87988033106400b800f002a0004016809d0032029c0b08027006a039c00e4019802e00b40078001013a0f2c2fd8b6b038a01ec00e4017802a003c0d88017057a041c0c88050802f08645d7800f002a000400582bd00560a7c044842506b200bc207858d099e134c0b18095097e054c0ba4015802a069c0078015007205240008017000604fc01d80d5003a03f40f383bb00d2015410c8084802f003c00a8149014a01ec007801502920004014801d015603a200ac017002a06a200bc03d011e00560078013857a01b2007c00f0032004c00a81b5002d004e009800f003300042db88688027005c0c880150162004c007800110be2104430837100321f4a00bc00f0002050a00ac00f00020492009c013001f005c15180210046003c071803b002a0eec1b8800100fe)) (q (ReplayFast.packedGroup 3 0x6406b8025054603d2002c067006100060098009005e008400c800f000a008c0058067002a0364265800100860514257811d003601040124023802616bc0044005802600240118005057606bc0164031975e008a017c02f0027004c000402f800200240c7802d8b5e002a015c00d005316cc0044005842e0012013c5b9001900060008052804b00043ca402380021dfa010c0010f55007600087b2803300043ac401780021e2200ac0010ed9003e0008746801b00043e1400b80021f12004c0010f8d001e00080090eb21f0c0358794800b0004002877e80070014000c015001e008c0c7801900420dc402184a50396) (ReplayFast.packedGroup 2 0xc0028001004d00160038001001e002c015842301760084004800500290026000803d0055001e000800d005204740008009002e004c056801d000e004400f40138002004c0064009823a00040068009002716e40054009800200340078117003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17282 : (runProg 6 (evenMask 217) (s17282,get4 s17282 0) p17282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u20 := (R u84 Z989 84)
  have u92 := (R u96 (R u84 (R u76 Z1456 76) 84) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s17282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5114 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1196,Z6434,Z1196,Z1196⟩,(R u45 Z2334 45),Z3455⟩,⟨⟨(R u76 Z182 76),(R Z5297 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1488 93),Z7058,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 (R u99 Z2604 99) 113),Z3794⟩,⟨⟨(R Z536 u12 12),(R Z5546 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1836,Z7504,Z1836,Z1836⟩,Z2942,(R Z4351 u112 112)⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z5866 u112 112),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u109 Z2121 109),(R u45 (R u29 Z3115 29) 45),(R Z4823 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5163 u78 78),Z35,Z35⟩,⟨(R u93 Z1287 93),(R Z6634 u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3503⟩,⟨⟨Z283,Z5430,Z283,Z283⟩,⟨(R u96 (R u93 Z1528 93) 96),Z7104,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u113 Z2714 113),Z3874⟩,⟨⟨(R Z692 u16 16),Z5576,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7609,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2988,Z4466⟩,⟨⟨Z1095,Z6006,Z1095,Z1095⟩,(R Z2185 u108 108),(R u64 Z3216 64),(R Z4865 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5209 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1356 u92 92),Z6876,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2512 113),Z3582⟩,⟨⟨Z354,(R Z5476 u112 112),Z354,Z354⟩,⟨(R u93 Z1592 93),Z7131,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2784 u120 120),(R Z4010 u72 72)⟩,⟨⟨Z883,Z5665,Z883,Z883⟩,⟨Z1969,(R Z7710 u92 92),Z1969,Z1969⟩,Z3026,(R (R Z4758 u72 72) u78 78)⟩,⟨⟨Z1140,Z6106,Z1140,Z1140⟩,Z2248,Z3317,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5241 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1408 u92 92),(R Z6986 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2550 113),Z3675⟩,⟨⟨(R u65 Z446 65),Z5508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1761 u97 97),Z7268,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u64 (R u56 Z2845 56) 64),(R Z4186 u78 78)⟩,⟨⟨(R Z959 u20 20),Z5806,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2030,Z3051,(R Z4799 u72 72)⟩,⟨⟨Z1167,Z6182,Z1167,Z1167⟩,(R u109 Z2314 109),Z3357,(R (R Z5071 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5124 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1204,Z6464,Z1204,Z1204⟩,(R u45 Z2339 45),Z3462⟩,⟨⟨(R u65 Z221 65),(R (R Z5304 u79 79) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1492 93),Z7064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 (R u99 Z2615 99) 113),Z3823⟩,⟨⟨(R Z564 u79 79),Z5553,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u99 Z1847 99),(R Z7539 u108 108),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2964,Z4370⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z5887,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,Z2150,(R u109 (R u93 Z3147 93) 109),(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5177 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1310,Z6678,Z1310,Z1310⟩,(R u64 Z2452 64),Z3527⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5437,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1535 93),Z7110,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u56 Z2749 56),Z3881⟩,⟨⟨Z696,Z5584,Z696,Z696⟩,⟨Z1937,(R Z7638 u92 92),Z1937,Z1937⟩,Z2994,Z4510⟩,⟨⟨Z1111,Z6022,Z1111,Z1111⟩,(R Z2210 u35 35),(R Z3261 u128 128),(R Z4870 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5217 u79 79) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1362,Z6905,Z1362,Z1362⟩,(R u113 Z2519 113),Z3591⟩,⟨⟨Z360,Z5488,Z360,Z360⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7147,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2792 56),(R Z4042 u72 72)⟩,⟨⟨(R Z906 u20 20),Z5707,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1975,(R Z7797 u108 108),Z1975,Z1975⟩,Z3031,(R (R Z4765 u72 72) u78 78)⟩,⟨⟨Z1145,Z6120,Z1145,Z1145⟩,(R Z2266 u12 12),Z3322,(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5246 u79 79),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1417,(R Z7009 u108 108),Z1417,Z1417⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨Z465,(R Z5516 u112 112),Z465,Z465⟩,⟨(R u103 (R u99 Z1798 99) 103),Z7324,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u64 (R u56 Z2849 56) 64),(R Z4206 u79 79)⟩,⟨⟨Z988,Z5814,Z988,Z988⟩,(R u56 Z2046 56),Z3062,(R Z4806 u72 72)⟩,⟨⟨Z1172,Z6214,Z1172,Z1172⟩,(R u109 Z2318 109),Z3382,(R Z5092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5150 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z6494 u92 92),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,(R (R Z2381 u78 78) u112 112),Z3488⟩,⟨⟨Z247,(R Z5311 u79 79),Z247,Z247⟩,⟨(R u93 Z1499 93),Z7095,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2652 u20 20),Z3840⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5566,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u99 Z1854 99),Z7570,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2976,(R Z4401 u112 112)⟩,⟨⟨(R u29 Z1056 29),Z5966,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z2158,(R u64 Z3169 64),(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5182 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,Z6684,Z1323,Z1323⟩,(R u49 Z2494 49),Z3536⟩,⟨⟨Z302,Z5442,Z302,Z302⟩,⟨(R u29 Z1566 29),Z7114,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2770,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z5620 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1948,Z7662,Z1948,Z1948⟩,Z3006,(R Z4702 u112 112)⟩,⟨⟨Z1117,Z6050,Z1117,Z1117⟩,(R u99 Z2230 99),(R u64 Z3267 64),(R Z4875 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5222 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,Z6954,Z1374,Z1374⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨Z369,(R Z5494 u112 112),Z369,Z369⟩,⟨Z1730,(R Z7156 u108 108),Z1730,Z1730⟩,(R u103 Z2829 103),(R Z4134 u78 78)⟩,⟨⟨(R u84 Z923 84),(R Z5782 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z7806,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3035,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨Z1151,Z6130,Z1151,Z1151⟩,(R u45 Z2299 45),Z3328,(R (R Z5059 u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5278 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1470 29),Z7041,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R u76 Z489 76),Z5522,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1818,(R Z7345 u92 92),Z1818,Z1818⟩,(R u64 (R u56 Z2857 56) 64),(R Z4250 u79 79)⟩,⟨⟨(R u84 Z1021 84),(R Z5845 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u56 Z2050 56),(R u64 Z3070 64),(R Z4812 u72 72)⟩,⟨⟨Z1180,Z6354,Z1180,Z1180⟩,(R u109 Z2324 109),Z3395,(R Z5099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5158 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z6514 u92 92),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,(R u45 Z2386 45),Z3496⟩,⟨⟨Z262,Z5425,Z262,Z262⟩,⟨(R u29 Z1508 29),(R Z7100 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u84 Z2670 84),Z3861⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5571,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u45 Z1879 45),(R Z7605 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2984,Z4414⟩,⟨⟨(R u93 Z1076 93),(R Z5986 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2179,(R Z3206 u128 128),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5190 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1351,Z6736,Z1351,Z1351⟩,(R u113 Z2506 113),Z3547⟩,⟨⟨(R Z323 u39 39),Z5470,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z7121 u92 92) u108 108),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2780,(R Z3994 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z7680,Z1962,Z1962⟩,Z3017,(R (R (R Z4751 u72 72) u78 78) u79 79)⟩,⟨⟨Z1132,Z6082,Z1132,Z1132⟩,(R Z2238 u108 108),(R u64 (R u56 Z3275 56) 64),(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5232 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1400,Z6974,Z1400,Z1400⟩,(R u49 Z2530 49),Z3637⟩,⟨⟨(R Z379 u16 16),(R Z5501 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1749,Z7219,Z1749,Z1749⟩,(R Z2835 u120 120),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z936,Z5799,Z936,Z936⟩,⟨(R u103 (R u99 Z2020 99) 103),Z7835,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z3044,(R (R (R Z4779 u72 72) u79 79) u112 112)⟩,⟨⟨Z1160,Z6154,Z1160,Z1160⟩,(R u45 Z2304 45),Z3351,(R (R Z5066 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5284 u79 79),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1484 93),Z7054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2588 49),Z3763⟩,⟨⟨(R Z510 u78 78),Z5529,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1832,Z7390,Z1832,Z1832⟩,Z2916,Z4334⟩,⟨⟨(R u84 Z1028 84),(R Z5855 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 Z2095 45),(R (R Z3100 u92 92) u128 128),(R Z4817 u72 72)⟩,⟨⟨Z1186,(R Z6406 u92 92),Z1186,Z1186⟩,(R u45 Z2330 45),Z3427,(R Z5109 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5118 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1198,(R Z6450 u92 92),Z1198,Z1198⟩,(R u45 Z2335 45),Z3456⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5300 u79 79),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1489 93),Z7060,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3797⟩,⟨⟨(R u76 Z541 76),Z5548,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1837,Z7507,Z1837,Z1837⟩,Z2946,Z4358⟩,⟨⟨(R u84 Z1038 84),(R Z5867 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z2122 109),(R u45 (R u29 Z3121 29) 45),(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5164 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z6654,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2420 109),Z3505⟩,⟨⟨Z292,Z5433,Z292,Z292⟩,⟨(R u96 (R u93 Z1530 93) 96),Z7105,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,Z2731,Z3875⟩,⟨⟨(R Z693 u16 16),(R Z5578 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7610,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2989,(R Z4494 u112 112)⟩,⟨⟨Z1096,Z6010,Z1096,Z1096⟩,(R Z2186 u108 108),Z3237,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5212 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1357 u92 92),Z6889,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2514 113),Z3585⟩,⟨⟨Z356,Z5478,Z356,Z356⟩,⟨(R u96 (R u80 Z1640 80) 96),Z7133,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R Z2786 u120 120),(R Z4022 u72 72)⟩,⟨⟨Z900,Z5671,Z900,Z900⟩,⟨Z1971,(R Z7725 u92 92),Z1971,Z1971⟩,Z3028,(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z1142,Z6108,Z1142,Z1142⟩,Z2253,Z3318,(R (R Z4895 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5242 u79 79) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1409 u92 92),(R Z6987 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2551 113),Z3710⟩,⟨⟨(R u65 Z447 65),Z5509,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1762 u97 97),Z7285,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u56 Z2846 56),(R Z4194 u79 79)⟩,⟨⟨(R Z960 u20 20),(R Z5808 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2041,Z3052,(R Z4800 u72 72)⟩,⟨⟨Z1169,Z6186,Z1169,Z1169⟩,(R u109 Z2315 109),Z3359,(R (R Z5072 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5126 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1205 56),(R Z6466 u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u109 Z2360 109),Z3463⟩,⟨⟨(R u65 Z227 65),(R (R Z5305 u79 79) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1493 93),Z7083,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5554 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u99 Z1848 99),Z7542,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2965,Z4374⟩,⟨⟨Z1042,Z5935,Z1042,Z1042⟩,Z2151,(R u109 (R u93 Z3150 93) 109),(R Z4835 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5178 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1315,Z6681,Z1315,Z1315⟩,(R Z2457 u16 16),Z3528⟩,⟨⟨(R Z298 u78 78),(R Z5438 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1553,(R Z7111 u108 108),Z1553,Z1553⟩,(R u56 Z2750 56),Z3882⟩,⟨⟨(R Z745 u16 16),Z5585,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1940,Z7644,Z1940,Z1940⟩,Z2996,Z4554⟩,⟨⟨Z1112,Z6030,Z1112,Z1112⟩,Z2212,Z3263,(R (R Z4871 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5219 u79 79),Z87,Z87⟩,⟨Z1368,Z6912,Z1368,Z1368⟩,(R u113 (R Z2521 u97 97) 113),Z3594⟩,⟨⟨Z363,(R Z5489 u112 112),Z363,Z363⟩,⟨Z1712,Z7148,Z1712,Z1712⟩,(R u56 Z2796 56),(R Z4046 u72 72)⟩,⟨⟨(R Z907 u20 20),Z5760,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z7798 u108 108),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z3032,(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z1146,Z6122,Z1146,Z1146⟩,(R Z2267 u12 12),Z3324,(R Z4902 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5253 u79 79) u112 112),Z141,Z141⟩,⟨(R (R Z1437 u12 12) u20 20),Z7029,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u113 Z2555 113),Z3726⟩,⟨⟨Z478,Z5518,Z478,Z478⟩,⟨(R u103 (R u99 Z1808 99) 103),Z7333,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u56 Z2853 56),(R Z4214 u79 79)⟩,⟨⟨(R u84 Z1016 84),Z5815,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u56 Z2047 56),(R u64 Z3065 64),(R Z4807 u72 72)⟩,⟨⟨Z1173,Z6238,Z1173,Z1173⟩,(R u109 Z2319 109),Z3385,(R Z5095 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5152 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1228 84),(R Z6504 u92 92),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2382,Z3489⟩,⟨⟨Z250,(R Z5312 u79 79),Z250,Z250⟩,⟨(R u29 Z1505 29),(R Z7096 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2662,Z3854⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5567 u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1856,Z7573,Z1856,Z1856⟩,Z2978,(R Z4402 u112 112)⟩,⟨⟨(R u29 Z1057 29),Z5974,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2159,Z3183,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5184 u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,Z6713,Z1327,Z1327⟩,(R u49 Z2496 49),Z3538⟩,⟨⟨Z305,(R Z5449 u112 112),Z305,Z305⟩,⟨(R u29 Z1567 29),Z7116,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2777,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z750,Z5622,Z750,Z750⟩,⟨Z1950,Z7663,Z1950,Z1950⟩,Z3009,(R Z4706 u112 112)⟩,⟨⟨Z1118,Z6054,Z1118,Z1118⟩,(R u99 Z2232 99),(R u64 (R u56 Z3269 56) 64),(R (R Z4884 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5228 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,Z6956,Z1380,Z1380⟩,(R u49 Z2526 49),Z3620⟩,⟨⟨Z372,Z5497,Z372,Z372⟩,⟨Z1734,Z7161,Z1734,Z1734⟩,(R u103 Z2830 103),(R Z4138 u78 78)⟩,⟨⟨(R u84 Z924 84),Z5786,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z2013 103),Z7810,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3037,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨Z1154,Z6138,Z1154,Z1154⟩,(R u45 Z2300 45),Z3333,(R (R Z5060 u78 78) u79 79)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5279 u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1474 29),Z7043,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨(R u76 Z499 76),Z5523,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1829,(R Z7370 u108 108),Z1829,Z1829⟩,(R u64 (R u56 Z2858 56) 64),Z4314⟩,⟨⟨(R u84 Z1022 84),(R Z5846 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u103 Z2057 103),(R u64 Z3071 64),(R Z4813 u72 72)⟩,⟨⟨Z1181,Z6372,Z1181,Z1181⟩,(R u109 Z2326 109),Z3401,(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5159 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z6550,Z1254,Z1254⟩,(R u45 Z2394 45),Z3498⟩,⟨⟨Z263,(R Z5426 u112 112),Z263,Z263⟩,⟨(R u29 Z1509 29),Z7101,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u84 Z2674 84),Z3866⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5572 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7606,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2985,Z4418⟩,⟨⟨(R u93 Z1077 93),Z5990,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2180,(R Z3207 u128 128),(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5191 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,Z6740,Z1353,Z1353⟩,(R u113 Z2507 113),Z3566⟩,⟨⟨(R Z326 u39 39),Z5472,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z7122 u92 92),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R Z2781 u120 120),(R Z3998 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1963,(R (R Z7705 u92 92) u108 108),Z1963,Z1963⟩,Z3018,(R (R Z4754 u72 72) u78 78)⟩,⟨⟨Z1133,Z6088,Z1133,Z1133⟩,Z2243,(R u64 Z3276 64),(R (R Z4889 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5233 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1403,Z6978,Z1403,Z1403⟩,(R u49 Z2531 49),Z3639⟩,⟨⟨(R u1 Z408 1),(R Z5502 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1756,Z7230,Z1756,Z1756⟩,(R u56 Z2841 56),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z953,Z5801,Z953,Z953⟩,⟨(R u103 (R u99 Z2021 99) 103),Z7844,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z3046,(R (R Z4781 u72 72) u79 79)⟩,⟨⟨Z1161,Z6156,Z1161,Z1161⟩,(R u45 Z2306 45),Z3352,(R (R Z5067 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z5293 u79 79) u112 112),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1485 93),Z7055,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2590 49),Z3773⟩,⟨⟨Z512,Z5530,Z512,Z512⟩,⟨Z1833,Z7493,Z1833,Z1833⟩,(R u113 Z2921 113),Z4342⟩,⟨⟨(R u84 Z1031 84),(R Z5856 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u109 Z2110 109),(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4819 u72 72)⟩,⟨⟨Z1191,Z6418,Z1191,Z1191⟩,(R u45 Z2331 45),Z3451,(R (R Z5110 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5121 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1200,Z6454,Z1200,Z1200⟩,(R u45 Z2336 45),Z3458⟩,⟨⟨(R u1 Z195 1),(R Z5301 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z7061 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 (R u99 Z2613 99) 113),Z3800⟩,⟨⟨(R u76 Z542 76),Z5550,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1838,Z7509,Z1838,Z1838⟩,Z2953,Z4362⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5868 u112 112),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R Z2133 u97 97),(R u45 (R u29 Z3124 29) 45),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5173 u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,Z6674,Z1307,Z1307⟩,(R u109 (R u103 Z2422 103) 109),Z3506⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5434,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1531 93),(R Z7107 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2734,Z3879⟩,⟨⟨(R Z694 u16 16),(R Z5579 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1924,Z7625,Z1924,Z1924⟩,Z2990,Z4502⟩,⟨⟨Z1107,Z6014,Z1107,Z1107⟩,(R Z2188 u108 108),(R Z3258 u128 128),(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5215 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1359 u92 92),Z6893,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2515 113),Z3587⟩,⟨⟨Z357,Z5479,Z357,Z357⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z7145 u108 108),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,Z2787,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z901,(R Z5700 u112 112),Z901,Z901⟩,⟨Z1972,Z7760,Z1972,Z1972⟩,Z3029,(R (R Z4762 u72 72) u78 78)⟩,⟨⟨Z1143,Z6114,Z1143,Z1143⟩,Z2254,Z3319,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5244 u79 79),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1410 u92 92),(R Z6988 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2552 113),Z3715⟩,⟨⟨Z455,Z5514,Z455,Z455⟩,⟨(R Z1763 u97 97),Z7312,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u56 Z2847 56),(R Z4198 u79 79)⟩,⟨⟨(R u84 Z967 84),(R Z5809 u112 112),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u56 Z2044 56),Z3060,(R Z4801 u72 72)⟩,⟨⟨Z1170,(R Z6190 u92 92),Z1170,Z1170⟩,(R u109 Z2316 109),Z3372,(R Z5088 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5133 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 Z1211 56),Z6474,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u109 Z2361 109),Z3464⟩,⟨⟨(R u65 Z232 65),(R (R Z5306 u79 79) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1494 93),Z7085,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 (R u99 Z2617 99) 113),Z3830⟩,⟨⟨(R u76 Z593 76),Z5556,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u99 Z1850 99),Z7559,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2973,Z4382⟩,⟨⟨(R u29 Z1044 29),Z5954,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2152,(R u109 (R u93 Z3151 93) 109),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5180 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,Z6682,Z1321,Z1321⟩,(R u49 Z2490 49),Z3531⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5440,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1564 29),Z7112,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2768,Z3885⟩,⟨⟨(R Z746 u16 16),Z5586,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1943,(R Z7660 u108 108),Z1943,Z1943⟩,Z2997,Z4582⟩,⟨⟨Z1114,Z6034,Z1114,Z1114⟩,(R Z2215 u35 35),(R u64 Z3265 64),(R Z4873 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5220 u79 79),Z88,Z88⟩,⟨Z1369,Z6927,Z1369,Z1369⟩,Z2522,Z3595⟩,⟨⟨Z365,Z5492,Z365,Z365⟩,⟨Z1723,Z7150,Z1723,Z1723⟩,(R Z2813 u39 39),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R u84 Z920 84),Z5773,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z7801 u108 108),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,Z3033,(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z1147,Z6124,Z1147,Z1147⟩,(R u45 Z2297 45),Z3325,(R Z4903 u72 72)⟩⟩,⟨⟨⟨Z148,(R (R Z5272 u79 79) u112 112),Z148,Z148⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),Z7037,(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,(R u113 Z2556 113),Z3729⟩,⟨⟨(R Z481 u12 12),Z5519,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z7335,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u64 (R u56 Z2854 56) 64),(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u84 Z1018 84),Z5816,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2048,Z3066,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1175,Z6274,Z1175,Z1175⟩,(R u109 Z2321 109),Z3392,(R Z5096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5155 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1229 96),(R (R Z6506 u92 92) u108 108),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u45 Z2383 45),Z3493⟩,⟨⟨Z258,Z5419,Z258,Z258⟩,⟨(R u29 Z1506 29),Z7097,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u84 Z2663 84),Z3855⟩,⟨⟨Z618,Z5569,Z618,Z618⟩,⟨Z1857,(R Z7580 u92 92),Z1857,Z1857⟩,Z2979,(R Z4403 u112 112)⟩,⟨⟨Z1065,Z5978,Z1065,Z1065⟩,Z2170,Z3201,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5185 u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,Z6719,Z1330,Z1330⟩,(R u49 Z2497 49),Z3540⟩,⟨⟨Z308,Z5466,Z308,Z308⟩,⟨(R u29 Z1568 29),(R Z7118 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2778,(R Z3990 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5637,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1957,Z7664,Z1957,Z1957⟩,Z3012,Z4722⟩,⟨⟨Z1119,(R Z6058 u92 92),Z1119,Z1119⟩,(R u99 Z2233 99),(R u64 Z3270 64),(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5229 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1382,Z6966,Z1382,Z1382⟩,(R u49 Z2528 49),Z3633⟩,⟨⟨(R Z374 u16 16),Z5498,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1735,Z7165,Z1735,Z1735⟩,(R u103 Z2832 103),(R Z4142 u78 78)⟩,⟨⟨Z927,Z5788,Z927,Z927⟩,⟨(R u103 (R u99 Z2015 99) 103),Z7813,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z3038,(R (R Z4775 u72 72) u79 79)⟩,⟨⟨Z1155,(R Z6142 u108 108),Z1155,Z1155⟩,(R u45 Z2302 45),Z3335,(R (R Z5063 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5280 u79 79) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1477 29),Z7045,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2577 49),Z3759⟩,⟨⟨(R u76 Z500 76),Z5525,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1830,Z7371,Z1830,Z1830⟩,(R u56 Z2859 56),Z4318⟩,⟨⟨(R u84 Z1025 84),Z5850,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3072,(R Z4814 u72 72)⟩,⟨⟨Z1182,Z6382,Z1182,Z1182⟩,(R u109 Z2328 109),Z3413,(R Z5103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5160 u78 78) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),Z6608,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2395 45),Z3500⟩,⟨⟨Z267,Z5428,Z267,Z267⟩,⟨(R u29 Z1510 29),Z7102,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2675 u120 120),Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5574,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1905 109),Z7607,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2986,Z4422⟩,⟨⟨(R u93 Z1082 93),Z5998,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2182,(R Z3208 u128 128),(R Z4861 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5192 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1354 u92 92),Z6821,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2510 113),Z3575⟩,⟨⟨(R u103 Z342 103),Z5474,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z7126 u92 92),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R Z2782 u120 120),(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1966,(R Z7706 u92 92),Z1966,Z1966⟩,Z3022,(R (R Z4755 u72 72) u78 78)⟩,⟨⟨Z1134,Z6094,Z1134,Z1134⟩,Z2245,(R u64 (R u56 Z3278 56) 64),(R Z4891 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5234 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,Z6979,Z1406,Z1406⟩,(R u49 Z2532 49),Z3641⟩,⟨⟨Z429,Z5506,Z429,Z429⟩,⟨(R Z1759 u97 97),Z7233,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u64 (R u56 Z2842 56) 64),(R Z4178 u78 78)⟩,⟨⟨Z954,(R Z5802 u112 112),Z954,Z954⟩,⟨(R u103 (R u99 Z2022 99) 103),Z7846,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3047,(R (R Z4782 u72 72) u79 79)⟩,⟨⟨Z1165,Z6170,Z1165,Z1165⟩,(R u45 Z2312 45),Z3353,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5295 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1486 93),Z7056,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2602 113),Z3774⟩,⟨⟨Z524,Z5531,Z524,Z524⟩,⟨Z1834,Z7496,Z1834,Z1834⟩,(R u113 Z2927 113),(R Z4349 u112 112)⟩,⟨⟨(R u84 Z1034 84),Z5861,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 Z2115 109),(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z4820 u72 72)⟩,⟨⟨Z1193,Z6420,Z1193,Z1193⟩,(R u45 Z2332 45),Z3452,(R Z5112 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5122 u78 78) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,Z6462,Z1201,Z1201⟩,(R u45 Z2338 45),Z3460⟩,⟨⟨(R u1 Z207 1),(R Z5302 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1491 93),Z7062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2614 113),Z3818⟩,⟨⟨(R u76 Z548 76),Z5552,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u99 Z1845 99),(R Z7517 u92 92),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2962,Z4366⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z5872,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,Z2136,(R u109 (R u93 Z3141 93) 109),(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5176 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1309,Z6676,Z1309,Z1309⟩,(R u64 Z2441 64),Z3525⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5436,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1533 93),Z7108,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 Z2745 56),Z3880⟩,⟨⟨(R Z695 u16 16),(R Z5580 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1925,(R Z7635 u92 92),Z1925,Z1925⟩,Z2991,Z4506⟩,⟨⟨Z1108,Z6018,Z1108,Z1108⟩,Z2189,(R Z3260 u128 128),(R Z4869 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5216 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z6903,Z1360,Z1360⟩,(R u113 Z2517 113),Z3589⟩,⟨⟨Z359,Z5480,Z359,Z359⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z7146,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,(R u56 Z2791 56),(R Z4038 u72 72)⟩,⟨⟨(R Z904 u20 20),(R Z5701 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1974,Z7761,Z1974,Z1974⟩,Z3030,(R (R (R Z4763 u72 72) u78 78) u112 112)⟩,⟨⟨Z1144,Z6118,Z1144,Z1144⟩,Z2259,Z3320,(R (R Z4897 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5245 u79 79),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1411 u92 92),Z6993,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨Z459,Z5515,Z459,Z459⟩,⟨(R u103 (R u99 Z1796 99) 103),Z7315,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u64 (R u56 Z2848 56) 64),(R Z4202 u79 79)⟩,⟨⟨(R u84 Z971 84),(R Z5810 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2045,Z3061,(R Z4803 u72 72)⟩,⟨⟨Z1171,Z6204,Z1171,Z1171⟩,(R u109 Z2317 109),Z3375,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5136 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 Z1217 56),Z6478,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2363 109),Z3465⟩,⟨⟨Z244,(R Z5310 u79 79),Z244,Z244⟩,⟨(R u93 Z1496 93),Z7087,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2628,Z3833⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5558,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u99 Z1851 99),(R Z7567 u92 92),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2975,Z4394⟩,⟨⟨(R u29 Z1051 29),Z5958,(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2156,Z3158,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5181 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,Z6683,Z1322,Z1322⟩,(R u49 Z2491 49),Z3533⟩,⟨⟨Z300,Z5441,Z300,Z300⟩,⟨(R u29 Z1565 29),Z7113,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2769,Z3886⟩,⟨⟨(R Z747 u16 16),Z5616,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1947,Z7661,Z1947,Z1947⟩,Z2999,(R Z4698 u112 112)⟩,⟨⟨Z1116,Z6046,Z1116,Z1116⟩,(R u99 Z2229 99),(R u64 (R u56 Z3266 56) 64),(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5221 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1370,(R Z6948 u92 92),Z1370,Z1370⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨Z366,Z5493,Z366,Z366⟩,⟨Z1729,(R Z7152 u108 108),Z1729,Z1729⟩,(R u103 Z2827 103),(R Z4130 u78 78)⟩,⟨⟨(R u84 Z921 84),(R Z5781 u112 112),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z7804,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3034,(R (R Z4769 u72 72) u79 79)⟩,⟨⟨Z1148,(R Z6126 u92 92),Z1148,Z1148⟩,(R u45 Z2298 45),Z3327,(R (R Z5058 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5276 u79 79),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z7040,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,(R u113 Z2557 113),Z3733⟩,⟨⟨(R Z483 u12 12),Z5520,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7338,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u64 (R u56 Z2855 56) 64),(R Z4246 u79 79)⟩,⟨⟨(R u84 Z1019 84),(R Z5844 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u56 Z2049 56),(R u64 Z3069 64),(R Z4810 u72 72)⟩,⟨⟨Z1177,Z6350,Z1177,Z1177⟩,(R u109 Z2322 109),Z3393,(R (R Z5097 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5156 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R Z6510 u92 92),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,(R u45 Z2385 45),Z3495⟩,⟨⟨Z261,Z5424,Z261,Z261⟩,⟨(R u29 Z1507 29),Z7099,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u84 Z2669 84),Z3857⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5570,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1870 u108 108),Z7589,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2983,Z4410⟩,⟨⟨(R u93 Z1070 93),Z5982,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2171,(R Z3205 u128 128),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5186 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1332,Z6723,Z1332,Z1332⟩,(R u49 Z2505 49),Z3542⟩,⟨⟨Z321,(R Z5468 u112 112),Z321,Z321⟩,⟨(R u29 Z1569 29),(R Z7120 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2779,(R Z3991 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5644 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1961,Z7665,Z1961,Z1961⟩,Z3015,Z4730⟩,⟨⟨Z1121,Z6070,Z1121,Z1121⟩,(R u99 Z2235 99),(R u64 (R u56 Z3272 56) 64),(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5230 u79 79) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,(R Z6971 u92 92),Z1383,Z1383⟩,(R u49 Z2529 49),Z3635⟩,⟨⟨(R Z377 u16 16),(R Z5500 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1736,Z7168,Z1736,Z1736⟩,(R u103 Z2833 103),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨Z934,(R Z5797 u112 112),Z934,Z934⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z7825 u108 108),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3043,(R (R Z4777 u72 72) u79 79)⟩,⟨⟨Z1158,Z6150,Z1158,Z1158⟩,(R u45 Z2303 45),Z3337,(R (R Z5064 u78 78) u79 79)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5282 u79 79),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u29 Z1483 29),Z7051,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2579 49),Z3761⟩,⟨⟨(R u76 Z501 76),(R Z5527 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1831,Z7373,Z1831,Z1831⟩,(R u56 Z2863 56),Z4322⟩,⟨⟨(R u84 Z1027 84),Z5852,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u45 Z2084 45),Z3080,(R Z4816 u72 72)⟩,⟨⟨Z1184,Z6402,Z1184,Z1184⟩,Z2329,Z3417,(R Z5108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5162 u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1281 93),Z6610,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2398 45),Z3501⟩,⟨⟨Z272,Z5429,Z272,Z272⟩,⟨(R u96 (R u93 Z1527 93) 96),Z7103,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u113 Z2708 113),Z3873⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5575,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1906 109),Z7608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2987,Z4462⟩,⟨⟨(R u93 Z1083 93),(R Z6002 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2184 u108 108),Z3211,(R (R Z4863 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5208 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1355 u92 92),(R Z6856 u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2511 113),Z3581⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5475,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1590 93),(R Z7130 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2783 u120 120),(R Z4003 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,(R Z7708 u92 92),Z1967,Z1967⟩,Z3024,(R (R Z4756 u72 72) u78 78)⟩,⟨⟨Z1139,Z6102,Z1139,Z1139⟩,Z2247,(R u64 (R u56 Z3281 56) 64),(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5240 u79 79),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1407 u92 92),(R Z6984 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2549 113),Z3672⟩,⟨⟨(R u65 Z441 65),Z5507,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1760 u97 97),(R Z7265 u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u56 Z2843 56),(R Z4182 u78 78)⟩,⟨⟨(R Z957 u20 20),Z5804,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u103 Z2027 103),Z3049,(R (R Z4783 u72 72) u79 79)⟩,⟨⟨Z1166,Z6178,Z1166,Z1166⟩,(R u109 Z2313 109),Z3355,(R (R Z5070 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5296 u79 79),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1487 93),(R Z7057 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2603 113),Z3793⟩,⟨⟨Z531,Z5545,Z531,Z531⟩,⟨Z1835,(R Z7501 u92 92),Z1835,Z1835⟩,(R u113 Z2934 113),(R Z4350 u112 112)⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z5862,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R u109 Z2116 109),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1195,Z6430,Z1195,Z1195⟩,(R u45 Z2333 45),Z3454,(R Z5113 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17282 ok17282)
