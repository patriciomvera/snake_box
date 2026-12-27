import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s22302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047581200) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 1144013269855109172) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 1130533262801600592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1941613)) (node (node (lf 13745036271621) (lf 864786796906020910) (lf 13745036271621) (lf 13745036271621)) (node (lf 11208532105) (lf 698139315498287116) (lf 11208532105) (lf 11208532105)) (node (lf 5839052807) (lf 9002947934765865107470) (lf 5839052807) (lf 5839052807)) (lf 17114783987)) (node (node (lf 96217938911367) (lf 810727104206766096) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 828747553654112278) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 130849266532384) (lf 5436448785) (lf 5436448785)) (lf 3440913)) (node (node (lf 1237015) (lf 85770229252124) (lf 1237015) (lf 1237015)) (node (lf 65425170178103) (lf 1130537658029604902) (lf 65425170178103) (lf 65425170178103)) (lf 17114587295) (lf 3195205))) (node (node (node (lf 1597579) (lf 95660598911000) (lf 1597579) (lf 1597579)) (node (lf 53328528777241) (lf 105559559422016) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058205) (lf 1130534364192292972) (lf 12685058205) (lf 12685058205)) (lf 8523735087)) (node (node (lf 9597722763) (lf 100062001127478) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 1130533258238197772) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 8707601875600417259542) (lf 15772262603) (lf 15772262603)) (lf 1007723)) (node (node (lf 44533509398543) (lf 864776894657298456) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 137999715434528) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907527) (lf 8707691956389057855526) (lf 65427317907527) (lf 65427317907527)) (lf 3408159)) (node (node (lf 18143619768341) (lf 918821193724297246) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 1071953478740197424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892547) (lf 3391829))) (node (node (node (lf 11074084997) (lf 819740898585133084) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 137998641618964) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1062924286098145288) (lf 12819292335) (lf 12819292335)) (lf 7449944145)) (node (node (lf 86321394720907) (lf 8322203715) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 1130511268139532302) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 9076861016248450646038) (lf 130306155323589) (lf 130306155323589)) (lf 1040481)) (node (node (lf 97316511015049) (lf 100062001020952) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717969971) (lf 129752774836256) (lf 7717969971) (lf 7717969971)) (node (lf 2056413) (lf 9076861048134287851600) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 253979) (lf 864785694777147436) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 1130537659237564472) (lf 12416639157) (lf 12416639157)) (lf 7852564517) (lf 3408225))) (node (node (node (lf 2617434119) (lf 86867861594142) (lf 2617434119) (lf 2617434119)) (node (lf 30239724199943) (lf 792718755695558664) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115624272048) (lf 675618011578810382) (lf 106115624272048) (lf 106115624272048)) (lf 16577896691)) (node (node (lf 7527046280383705464964) (lf 6641530507245635469328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 891797948303196180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862215) (lf 1062946276330831904) (lf 7449862215) (lf 7449862215)) (lf 3482023)) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1071946881670430756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369941) (lf 3522871)) (node (node (lf 103914386137229) (lf 9371765740242601426990) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 1130538759554515012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7986798663) (lf 3277173)))) (node (node (node (node (lf 548871) (lf 783715955024183312) (lf 548871) (lf 548871)) (node (lf 18144022470681) (lf 918834387863830582) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575901) (lf 1130537660848177232) (lf 4362575901) (lf 4362575901)) (lf 7315497005)) (node (node (lf 1188963496839159814) (lf 95668451377198) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416589989) (lf 747682759690207244) (lf 12416589989) (lf 12416589989)) (node (lf 1630405) (lf 7674584206371291693076) (lf 1630405) (lf 1630405)) (lf 16577781943)) (node (node (lf 783713206245908618) (lf 864770299735310352) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959783715651750) (lf 936833944711200790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 7674593222366639472676) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 47830836371475) (lf 774706005648179230) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 1130504673351368752) (lf 65424633159703) (lf 65424633159703)) (lf 12986944728738600452128) (lf 3293511))) (node (node (node (lf 1089541) (lf 10939432984) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 1144019866925105216) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592311) (lf 1108015258960576620) (lf 4362592311) (lf 4362592311)) (lf 140203773485231)) (node (node (lf 24740152582155) (lf 105559559241763) (lf 24740152582155) (lf 24740152582155)) (node (lf 11611234443) (lf 698139315632504846) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 7305703369191469744150) (lf 44535388921925) (lf 44535388921925)) (lf 8389566573)) (node (node (lf 26940249612301) (lf 864777994168942616) (lf 26940249612301) (lf 26940249612301)) (node (lf 97318524526737) (lf 138000520839200) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856248672278) (lf 828759095439196208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522847)) (node (node (lf 31338296188951) (lf 1144001175227121694) (lf 31338296188951) (lf 31338296188951)) (node (lf 1515577) (lf 1107982275759226928) (lf 1515577) (lf 1515577)) (lf 1925283) (lf 3424599))) (node (node (node (lf 13221601413) (lf 89620667432988) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 96767426125872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325167) (lf 9076861008551869251592) (lf 17114325167) (lf 17114325167)) (lf 7449747505)) (node (node (lf 86321394720901) (lf 139646433230915) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 85221681463310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1062939679260966944) (lf 121509793800333) (lf 121509793800333)) (lf 1024065)) (node (node (lf 114910844559501) (lf 105561438289944) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 138005084799008) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 9076897092324469669996) (lf 2056415) (lf 2056415)) (lf 3506477)) (node (node (lf 1302683) (lf 918828890305691692) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 1130512371275055172) (lf 12953526453) (lf 12953526453)) (lf 15906676901) (lf 3162467))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1130511267736879112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 8781325797102559870990) (lf 614467) (lf 614467)) (lf 2007157)) (node (node (lf 1171471) (lf 7084261372214724771856) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 85222084116500) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879407054862) (lf 101162049536032) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 3211529)) (node (node (lf 46731190542357) (lf 783712103512260636) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 882796796832153638) (lf 134702591025301) (lf 134702591025301)) (lf 8389369885) (lf 3359035)) (node (node (lf 990895282651873428) (lf 95665833820206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 138001997692998) (lf 1548443) (lf 1548443)) (lf 16040911047) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 89619862126608) (lf 1204357) (lf 1204357)) (node (lf 18144022437905) (lf 100063880413238) (lf 18144022437905) (lf 18144022437905)) (node (lf 8389107765) (lf 138004547862632) (lf 8389107765) (lf 8389107765)) (lf 130307833233612)) (node (node (lf 9731907717) (lf 98966985949236) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 882790748511567884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630345) (lf 792716001010778134) (lf 1630345) (lf 1630345)) (lf 16577896633)) (node (node (lf 9346855575561) (lf 79173159387152) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 1062934734277804054) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158341) (lf 7674737337554715590692) (lf 64327135158341) (lf 64327135158341)) (lf 3522841)) (node (node (lf 100615985488019) (lf 810734802667208734) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 1130512369932877872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 942183) (lf 3440973))) (node (node (node (lf 4630585349) (lf 8322048024) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 1144026463994871884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4228309023) (lf 1130538762775740532) (lf 4228309023) (lf 4228309023)) (lf 131407344877742)) (node (node (lf 24740957921293) (lf 105564056027200) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 137998239006734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 8781442895090918227990) (lf 59928820162629) (lf 59928820162629)) (lf 115457101795695841518534718)) (node (node (lf 44533509398537) (lf 918828887084204056) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460909) (lf 107756703186971) (lf 12953460909) (lf 12953460909)) (node (lf 761939) (lf 9076861030542101807152) (lf 761939) (lf 761939)) (lf 3227941)) (node (node (lf 31337759285257) (lf 783720899605282860) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 1130512370469748792) (lf 35737953542169) (lf 35737953542169)) (lf 1876069) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 1144000075715338268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 138005084799003) (lf 15369347237) (lf 15369347237)) (node (lf 35737953509409) (lf 828739301008474124) (lf 35737953509409) (lf 35737953509409)) (lf 893009)) (node (node (lf 112710479126669) (lf 139651063988348) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 1130534357884059662) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 882796790993436704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3187075)) (node (node (lf 1204243) (lf 8322285592) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 891802896575283236) (lf 31339638579221) (lf 31339638579221)) (lf 1663131) (lf 3457327)) (node (node (lf 33537319477261) (lf 94566322274348) (lf 33537319477261) (lf 33537319477261)) (node (lf 516157) (lf 138001863475268) (lf 516157) (lf 516157)) (lf 1099008066820014244) (lf 3211625))) (node (node (node (lf 11208351879) (lf 878307491996762156) (lf 11208351879) (lf 11208351879)) (node (lf 15503581351) (lf 85221278810120) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 891790796242812942) (lf 1728707) (lf 1728707)) (lf 13724904574675183108148)) (node (node (lf 3154255887) (lf 6641602564839673528336) (lf 3154255887) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 1071941933398343700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223437) (lf 891820483057057824) (lf 6510223437) (lf 6510223437)) (lf 3326217)) (node (node (lf 83417800140907063963435012) (lf 819740900531290140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 936839992360697894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794719) (lf 3522875)) (node (node (lf 34636831121423) (lf 819754094670823476) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564827) (lf 1130534361642156102) (lf 1564827) (lf 1564827)) (lf 15503777959) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 79173159247888) (lf 1335431) (lf 1335431)) (node (lf 53328528793617) (lf 918839885421969472) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953559221) (lf 138005084799080) (lf 12953559221) (lf 12953559221)) (lf 1067481769849749676)) (node (node (lf 1138699) (lf 98964368547892) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 936833944040112140) (lf 101166882275464) (lf 101166882275464)) (node (lf 1712265) (lf 82470351667222) (lf 1712265) (lf 1712265)) (lf 2056315)) (node (node (lf 18143082831881) (lf 1143993478645809168) (lf 18143082831881) (lf 18143082831881)) (node (lf 4362477615) (lf 1098963531296833558) (lf 4362477615) (lf 4362477615)) (node (lf 12544200348022960848916) (lf 9002947946860493013028) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3473693)) (node (node (lf 100066162565266) (lf 7527136360068471586846) (lf 100066162565266) (lf 100066162565266)) (node (lf 135801968418967) (lf 138000521297968) (lf 135801968418967) (lf 135801968418967)) (lf 1876163) (lf 3408207))) (node (node (node (lf 4630683653) (lf 878296495806578716) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 139646433460310) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 7305586267904576503816) (lf 12953575607) (lf 12953575607)) (lf 7449976937)) (node (node (lf 42334217805837) (lf 112156629106755) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 792718756098211854) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8707800033984021921814) (lf 59928551661581) (lf 59928551661581)) (lf 9408965512754617893054)) (node (node (lf 82209907429036952849055752) (lf 95665833492504) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 864788446912544912) (lf 138001997414432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 680011) (lf 9076861034940148318264) (lf 680011) (lf 680011)) (lf 3162407)) (node (node (lf 10330428900450345598996) (lf 810742499248603180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1405158271937331224) (lf 138001058168888) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 7047258149) (lf 3490139))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 1130481580922486792) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 7674584201973245181964) (lf 869299194305118384) (lf 869299194305118384)) (lf 860209)) (node (node (lf 112711552835717) (lf 864770297587499024) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 792718756500865044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436399631) (lf 1098969576328445984) (lf 5436399631) (lf 5436399631)) (lf 3293443)) (node (node (lf 10134659219) (lf 711654508803112988) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 936838890701586468) (lf 31339638464533) (lf 31339638464533)) (lf 6510321741) (lf 3359031)) (node (node (lf 85837127537679366701088780) (lf 810743598760230958) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516139) (lf 1130534361507938372) (lf 516139) (lf 516139)) (lf 7047274567) (lf 3285391))) (node (node (node (lf 13356032135) (lf 94564442988588) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 1130534357481406472) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758931077) (lf 7674584203072756809742) (lf 13758931077) (lf 13758931077)) (lf 2023543)) (node (node (lf 87420906365063) (lf 7084333429808762830864) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 1130494776001740822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223377) (lf 1071965570347876384) (lf 6510223377) (lf 6510223377)) (lf 3195149)) (node (node (lf 98966516703378) (lf 9371810766343270563868) (lf 98966516703378) (lf 98966516703378)) (node (lf 9002857885867424645268) (lf 1062940781927301158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523604055) (lf 3440961)) (node (node (lf 86441664369572614550798350) (lf 918833285667848244) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056371) (lf 1130538759688732742) (lf 2056371) (lf 2056371)) (lf 16040960235) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 878288798419763216) (lf 155653) (lf 155653)) (node (lf 999903581552459926) (lf 1144013269855338548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 1071971070926241872) (lf 1548349) (lf 1548349)) (lf 8389501029)) (node (node (lf 9739988966106397196292) (lf 918829992434565166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 698140415009931276) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504384708614) (lf 9076861011850404134926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880247)) (node (node (lf 6420178585566483398790) (lf 810727106085814288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 828744803063103510) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223377) (lf 1071986461069115424) (lf 6510223377) (lf 6510223377)) (lf 3457297)) (node (node (lf 30238650343447) (lf 1144000075715575836) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 1107976778201088038) (lf 31339772698647) (lf 31339772698647)) (lf 53332689952801) (lf 3293509))) (node (node (node (lf 1335443) (lf 107214597963800) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 105561438470208) (lf 35736342732817) (lf 35736342732817)) (node (lf 12684992669) (lf 1099008061853302892) (lf 12684992669) (lf 12684992669)) (lf 909359)) (node (node (lf 11476787339) (lf 100066497888310) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 1071941932861472780) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 7305658333195195957270) (lf 13758980235) (lf 13758980235)) (lf 2089211)) (node (node (lf 18143082815497) (lf 85768349646872) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362477585) (lf 137999849668640) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 891803992664358950) (lf 65426780905495) (lf 65426780905495)) (lf 3440927)) (node (node (lf 13745439023113) (lf 86869740781598) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1130534360165761072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892515) (lf 3424597))) (node (node (node (lf 13221568645) (lf 864776894858919964) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 16844587035) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 7674584199774221926408) (lf 12819292319) (lf 12819292319)) (lf 7449944113)) (node (node (lf 95117487743115) (lf 10939760736) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 891797947900542990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 828752495148040224) (lf 114912724033677) (lf 114912724033677)) (lf 1040449)) (node (node (lf 114908697059465) (lf 100063880069144) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 138004547862560) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 1071986461069115496) (lf 1810587) (lf 1810587)) (lf 3375405)) (node (node (lf 221203) (lf 9371810775139363586092) (lf 221203) (lf 221203)) (node (lf 12953526455) (lf 1130538758749208632) (lf 12953526455) (lf 12953526455)) (lf 6778560549) (lf 3440993))) (node (node (node (lf 4764917767) (lf 89620801880094) (lf 4764917767) (lf 4764917767)) (node (lf 56628540203047) (lf 1130500272620437512) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115490054320) (lf 6493929531958414721038) (lf 106115490054320) (lf 106115490054320)) (lf 16577880275)) (node (node (lf 7527046286980976582794) (lf 7084252365015470014480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1130512368053829652) (lf 1433647) (lf 1433647)) (node (lf 6375923727) (lf 1098975073886666784) (lf 6375923727) (lf 6375923727)) (lf 3514795)) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 792724804284579878) (lf 99517816152213) (lf 99517816152213)) (lf 6241820701) (lf 3178809)) (node (node (lf 121508719730837) (lf 864786792409727022) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564861) (lf 936857584546742342) (lf 1564861) (lf 1564861)) (lf 7986798631) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297594512916496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470673) (lf 9371864823832450269238) (lf 18144022470673) (lf 18144022470673)) (node (lf 8389140541) (lf 1107999867945271376) (lf 8389140541) (lf 8389140541)) (lf 68726792429613)) (node (node (lf 1188963496839159812) (lf 95665833664558) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11879620745) (lf 1130494775330652172) (lf 11879620745) (lf 11879620745)) (node (lf 13356277897) (lf 8707655917696434176020) (lf 13356277897) (lf 13356277897)) (lf 140204310421687)) (node (node (lf 783713206245908614) (lf 864770301614358544) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715651726) (lf 1130517865746268182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718232147) (lf 7674638258362913259556) (lf 7718232147) (lf 7718232147)) (lf 3375385)) (node (node (lf 47832446984211) (lf 783713203023888414) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 882802294390292528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 843877) (lf 3342663))) (node (node (node (lf 872488965) (lf 13086933016) (lf 872488965) (lf 872488965)) (node (lf 53328528744465) (lf 112158508236876) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362592303) (lf 1130537662861443182) (lf 4362592303) (lf 4362592303)) (lf 140203773452463)) (node (node (lf 24740957888523) (lf 105564055797824) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 1130484879860072462) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 7674638250666331865110) (lf 44535388921869) (lf 44535388921869)) (lf 8389566557)) (node (node (lf 44533509398541) (lf 86867190202392) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460911) (lf 101158828113947) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248573974) (lf 8707691961886615994416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244321)) (node (node (lf 31337759301641) (lf 86869740879902) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 1130538758212337712) (lf 35737953558581) (lf 35737953558581)) (lf 1990851) (lf 3473751))) (node (node (node (lf 11074183301) (lf 85768349966364) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 107762542403652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 738667307118886924) (lf 17114325151) (lf 17114325151)) (lf 893033)) (node (node (lf 95117487743109) (lf 139651063988320) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 137998239596558) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1071946878649925664) (lf 130305886822541) (lf 130305886822541)) (lf 8389402689)) (node (node (lf 114910844559497) (lf 1144019866924613656) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 747687708499165220) (lf 16308953267) (lf 16308953267)) (lf 1826971) (lf 3359023)) (node (node (lf 1269907) (lf 94564443127852) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 936856485035114564) (lf 12953526453) (lf 12953526453)) (lf 16443547845) (lf 3195235))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 891787497707888648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 738668406630514702) (lf 680003) (lf 680003)) (lf 68727329415221)) (node (node (lf 1140973579) (lf 711647912404434960) (lf 1140973579) (lf 1140973579)) (node (lf 25841409253391) (lf 137998642249748) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407022094) (lf 1062950674377408544) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 3227913)) (node (node (lf 46732801155093) (lf 783712105391308828) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 1130511269750145062) (lf 103915996881045) (lf 103915996881045)) (lf 14832738461) (lf 3391803)) (node (node (lf 990895282651873420) (lf 95665833902126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 1062958374113345606) (lf 2056381) (lf 2056381)) (lf 16040911015) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 79171280199696) (lf 1335429) (lf 1335429)) (node (lf 35736342749209) (lf 1144014369366736950) (lf 35736342749209) (lf 35736342749209)) (node (lf 4094009373) (lf 130852286480488) (lf 4094009373) (lf 4094009373)) (lf 130307833233580)) (node (node (lf 9731907717) (lf 98962489376803) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275492) (lf 1130511268005314572) (lf 101166882275492) (lf 101166882275492)) (node (lf 1712325) (lf 828744798566613014) (lf 1712325) (lf 1712325)) (lf 2023609)) (node (node (lf 18143082831885) (lf 79171280355344) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941189365777) (lf 1130533258909286422) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 936838889426518052) (lf 46734814781461) (lf 46734814781461)) (lf 3375389)) (node (node (lf 100615985488007) (lf 7527091324072197799966) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 936845489918836784) (lf 101717107859607) (lf 101717107859607)) (lf 106994141370981130044981282) (lf 3457357))) (node (node (node (lf 2483134469) (lf 734173611149213724) (lf 2483134469) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 8322285652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228243487) (lf 8707529810309797806088) (lf 4228243487) (lf 4228243487)) (lf 139654017663150)) (node (node (lf 42333143965709) (lf 105561438314560) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 738675560569667598) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7674674279463350894614) (lf 44535388872717) (lf 44535388872717)) (lf 1148555360443678910)) (node (node (lf 82208726765350394861289480) (lf 94564442800152) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879686289) (lf 138001863180320) (lf 11879686289) (lf 11879686289)) (node (lf 761931) (lf 8707746009480191049784) (lf 761931) (lf 761931)) (lf 3260709)) (node (node (lf 31338296188937) (lf 783720901484331052) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511056563710617616408) (lf 936849887965347896) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 7315726437) (lf 3391835))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 135250333098102) (lf 12148056197) (lf 12148056197)) (node (lf 4362543153) (lf 76972793528332) (lf 4362543153) (lf 4362543153)) (lf 892977)) (node (node (lf 112711552868493) (lf 702640708586242064) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 1130538755930636302) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 891803990382395424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195139)) (node (node (lf 1543675923) (lf 139646433230872) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1130512369127571492) (lf 29140480991253) (lf 29140480991253)) (lf 9224371956932425629850) (lf 3506479)) (node (node (lf 51129505521677) (lf 1144008871808598060) (lf 51129505521677) (lf 51129505521677)) (node (lf 499763) (lf 1062957274601717828) (lf 499763) (lf 499763)) (lf 1892455) (lf 3260777))) (node (node (node (lf 13355835527) (lf 918828892922937388) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 137997836943368) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 936826793187606542) (lf 1613893) (lf 1613893)) (lf 16443662517)) (node (node (lf 3154370575) (lf 7527046280379342618640) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 1130534358286712852) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 663629) (lf 936857579513495584) (lf 663629) (lf 663629)) (lf 3358987)) (node (node (lf 99516339626131) (lf 819740902410338332) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1130517866820010022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523620447) (lf 3350935)) (node (node (lf 86440483642843358226989070) (lf 819754096549871668) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2056383) (lf 1098987171132375110) (lf 2056383) (lf 2056383)) (lf 1108016365720617126) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 107212048400400) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 105559559405632) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559213) (lf 135250333057128) (lf 12953559213) (lf 12953559213)) (lf 130307430383788)) (node (node (lf 1006739467) (lf 1144013272338382900) (lf 1006739467) (lf 1006739467)) (node (lf 101166882259080) (lf 85221547245580) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362498449544) (lf 1062931982679539734) (lf 114362498449544) (lf 114362498449544)) (lf 1024123)) (node (node (lf 26939175854089) (lf 1143993478646038544) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 1107970730551590934) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262509879316) (lf 9076734923155465437220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3490077)) (node (node (lf 100065692762246) (lf 864777996316704798) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642742935) (lf 1062946276330831899) (lf 105015642742935) (lf 105015642742935)) (lf 1876131) (lf 3457359))) (node (node (node (lf 4630814725) (lf 783715955829489692) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 139646433460320) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 8707538817509052563464) (lf 12953575599) (lf 12953575599)) (lf 909421)) (node (node (lf 80999653353768227677749252) (lf 6443139139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 1130500273023090702) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1062931982680129558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1040509)) (node (node (lf 79724190736521) (lf 98962489376792) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 114359611818016) (lf 1466419) (lf 1466419)) (node (lf 614427) (lf 9076861041537218084932) (lf 614427) (lf 614427)) (lf 3211559)) (node (node (lf 10330428900450345598984) (lf 819749696624312364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1405158271937314840) (lf 1062950677531951160) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 7315693637) (lf 3539291))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 1130485978969063432) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 6789194529629104635916) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047094321)) (node (node (lf 112711552966797) (lf 79171279847440) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 1130500273425743892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005647) (lf 828759092217905184) (lf 6376005647) (lf 6376005647)) (lf 3318163)) (node (node (lf 12013707411) (lf 711654509474201628) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 1130517866685792292) (lf 64325255864357) (lf 64325255864357)) (lf 8389402717) (lf 3424567)) (node (node (lf 85837127663781805736280084) (lf 7527091332868290822190) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516123) (lf 1098986071620747332) (lf 516123) (lf 516123)) (lf 7047274535) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 94568939749420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1130538755527983112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 6789194530728616263694) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 65428660084791)) (node (node (lf 96216999387271) (lf 783705506442493968) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 792718756635082774) (lf 97318524477583) (lf 97318524477583)) (node (lf 663569) (lf 1107994367903711264) (lf 663569) (lf 663569)) (lf 3244301)) (node (node (lf 98966046916740) (lf 918820094212669468) (lf 98966046916740) (lf 98966046916740)) (node (lf 1499191) (lf 1130533259983028262) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3473729)) (node (node (lf 86441664369572064459407374) (lf 918833288352202804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 114359612014672) (lf 1400987) (lf 1400987)) (lf 15906726059) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 774708755769425936) (lf 90119) (lf 90119)) (node (lf 999903581552459918) (lf 864791190456238134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 1130534362313244752) (lf 4362575925) (lf 4362575925)) (lf 8389501005)) (node (node (lf 1188959098322862084) (lf 918841538044854318) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 85221546655756) (lf 11879637129) (lf 11879637129)) (node (lf 126457193447558) (lf 792714901499150356) (lf 126457193447558) (lf 126457193447558)) (lf 17114783975)) (node (node (lf 711647915559436422) (lf 819734303461523472) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384938639) (lf 1130504671606538262) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1099008059235991584) (lf 14027432081) (lf 14027432081)) (lf 3522835)) (node (node (lf 47830836387863) (lf 1144000075715805212) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 1130538757541249062) (lf 65424767508519) (lf 65424767508519)) (lf 53332555735073) (lf 3342661))) (node (node (node (lf 1597587) (lf 112161125400600) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 105561438552128) (lf 53328528777233) (lf 53328528777233)) (node (lf 864795044384964764) (lf 1130537662727225452) (lf 864795044384964764) (lf 864795044384964764)) (lf 7449960495)) (node (node (lf 7453250302387237781643) (lf 918839888039215168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181000715) (lf 1107970729880502284) (lf 7181000715) (lf 7181000715)) (node (lf 15772246155) (lf 8707610882799672016918) (lf 15772246155) (lf 15772246155)) (lf 2056435)) (node (node (lf 26939175837705) (lf 85770228695064) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702701) (lf 96767425511456) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 9076861025044543668262) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473695)) (node (node (lf 31337759301653) (lf 86867861749790) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 1098975076504469552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990891) (lf 3359063))) (node (node (node (lf 10000375941) (lf 918823944650850332) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 90170356359204) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 7305658325498614562824) (lf 17114325175) (lf 17114325175)) (lf 909393)) (node (node (lf 112709673787531) (lf 8322285635) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421184014633310388236) (lf 936833944174329870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 891802890870751264) (lf 130306960662733) (lf 130306960662733)) (lf 8523620417)) (node (node (lf 114910844559503) (lf 1144014369366392856) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 138004682096672) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 1108015258624950376) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 221195) (lf 918828887621337132) (lf 221195) (lf 221195)) (node (lf 12953526455) (lf 891820483057057819) (lf 12953526455) (lf 12953526455)) (lf 16443613413) (lf 3473761))) (node (node (node (lf 4765048839) (lf 86869740642334) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 1130504670667014152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 6789077437138304417806) (lf 565315) (lf 565315)) (lf 16577880243)) (node (node (lf 7527046286980775231620) (lf 702640713149677584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 936833944576983060) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449665551) (lf 891813885987192864) (lf 7449665551) (lf 7449665551)) (lf 3547567)) (node (node (lf 46732801122323) (lf 774704904257503260) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 1130500274633703462) (lf 101716973625493) (lf 101716973625493)) (lf 8389369933) (lf 3211577)) (node (node (lf 846763051944411276) (lf 864786794288775214) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 1130517868967493702) (lf 1548467) (lf 1548467)) (lf 6912794663) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 918823943845543952) (lf 1106053) (lf 1106053)) (node (lf 35736342749213) (lf 100062001283126) (lf 35736342749213) (lf 35736342749213)) (node (lf 4094074925) (lf 1130538760359821392) (lf 4094074925) (lf 4094074925)) (lf 68726792233005)) (node (node (lf 9731907719) (lf 864790095440904244) (lf 9731907719) (lf 9731907719)) (node (lf 12416491657) (lf 792718755963994124) (lf 12416491657) (lf 12416491657)) (node (lf 1712327) (lf 8707691946493453205524) (lf 1712327) (lf 1712327)) (lf 1144050111280365750)) (node (node (lf 783713206178758790) (lf 9371810759746200797200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 85222218334230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 7674674287159932289060) (lf 5839151123) (lf 5839151123)) (lf 3408153)) (node (node (lf 47832447049751) (lf 783713204902936606) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 1130511270421233712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 942181) (lf 3375437))) (node (node (node (lf 1409359877) (lf 6442999832) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 112158508318796) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 1108016360619688046) (lf 4362592287) (lf 4362592287)) (lf 139654017663206)) (node (node (lf 15944059559941) (lf 105559559266368) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452171) (lf 698140415144149006) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 792716004769005590) (lf 42336231399437) (lf 42336231399437)) (lf 114852565098911132447113276)) (node (node (lf 26940249612297) (lf 86867861291032) (lf 26940249612297) (lf 26940249612297)) (node (lf 11879702673) (lf 101163324604448) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038389123694614) (lf 1062946276331290672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178789)) (node (node (lf 18143619751945) (lf 1144001175227203614) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 1130511270958104632) (lf 31339772813337) (lf 31339772813337)) (lf 1990819) (lf 3490135))) (node (node (node (lf 13221666949) (lf 89620667662364) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 129752774959212) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 747674506507845644) (lf 1581121) (lf 1581121)) (lf 7315726417)) (node (node (lf 112709673787525) (lf 139648916504700) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 1062934733740933134) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1098968476816801824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 794689)) (node (node (lf 936845489248256136) (lf 6443155480) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929043885775664726162) (lf 792723704772952100) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728667) (lf 3408175)) (node (node (lf 1269899) (lf 94564443144236) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 1130517868833275972) (lf 1515701) (lf 1515701)) (lf 16443547813) (lf 3309923))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 1130512367248523272) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 792711602964267022) (lf 1614019) (lf 1614019)) (lf 68727329300533)) (node (node (lf 25840603766799) (lf 711647914283483152) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 1062934734143586324) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879004368910) (lf 1098979471933243424) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 3260681)) (node (node (lf 29139004465157) (lf 810733701276532764) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 891803996086911014) (lf 134702322458773) (lf 134702322458773)) (lf 1826911) (lf 3473723)) (node (node (lf 8117414155484147122316) (lf 1144009971320225838) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 1130533262130511942) (lf 1564851) (lf 1564851)) (lf 16577781959) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107212048171024) (lf 1138823) (lf 1138823)) (node (lf 53328528793625) (lf 1144014369366966326) (lf 53328528793625) (lf 53328528793625)) (node (lf 8389107757) (lf 138004682096744) (lf 8389107757) (lf 8389107757)) (lf 1067481769849749676)) (node (node (lf 1122437) (lf 98962489499700) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 891797947766325260) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027366537) (lf 891795194289324054) (lf 14027366537) (lf 14027366537)) (lf 2007225)) (node (node (lf 26939175854093) (lf 79173159403536) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719405) (lf 1071941933532561430) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 8707800041680603316260) (lf 51132995510293) (lf 51132995510293)) (lf 3391773)) (node (node (lf 819742003734659206) (lf 819742000042917918) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 1130517867491098672) (lf 135802102669463) (lf 135802102669463)) (lf 1892581) (lf 3490125))) (node (node (node (lf 4630618117) (lf 711654507528044572) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972919787536) (lf 139646433460308) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8523341871) (lf 6124994647185017716744) (lf 8523341871) (lf 8523341871)) (lf 139654017630382)) (node (node (lf 42334217707533) (lf 107215269625920) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 747682759824424974) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 8707691947592964833302) (lf 51132727140365) (lf 51132727140365)) (lf 1148555360443547838)) (node (node (lf 82209907429036952849072140) (lf 94566321848344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 106114751766673) (lf 108856349032475) (lf 106114751766673) (lf 106114751766673)) (node (lf 761883) (lf 8707800052675719594040) (lf 761883) (lf 761883)) (lf 3309861)) (node (node (lf 84626873552489231146975240) (lf 7527082324569524437036) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1405158271937331252) (lf 1130517868027969592) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 7852597349) (lf 3440987))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 698134917183275016) (lf 15369412773) (lf 15369412773)) (node (lf 4362543137) (lf 1062926485121400844) (lf 4362543137) (lf 4362543137)) (lf 7315529777)) (node (node (lf 95118293049477) (lf 711647907975200784) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 738675560972320788) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747531) (lf 936839987327189024) (lf 7449747531) (lf 7449747531)) (lf 3219847)) (node (node (lf 5570207763) (lf 139646433460248) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412517) (lf 936838887815544859) (lf 64324987412517) (lf 64324987412517)) (lf 1810525) (lf 3522863)) (node (node (lf 33537050976269) (lf 1144008871808827436) (lf 33537050976269) (lf 33537050976269)) (node (lf 499755) (lf 1130533261996294212) (lf 499755) (lf 499755)) (lf 7449944167) (lf 3309929))) (node (node (node (lf 11208417415) (lf 918841537910636588) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 1062934733338279944) (lf 15503646887) (lf 15503646887)) (node (lf 11953940561512599404548) (lf 1062927584633028622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16443547829)) (node (node (lf 87420906365067) (lf 774698307187736592) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957880799342247591950) (lf 1130538756333289492) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448785) (lf 108858631045152) (lf 5436448785) (lf 5436448785)) (lf 3490059)) (node (node (lf 99516339626117) (lf 864776896805077020) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 91269867831334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338079) (lf 3375425)) (node (node (lf 86441664234464075638292494) (lf 864790090944610356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1466539) (lf 1130537660177088582) (lf 1466539) (lf 1466539)) (lf 197919140266084) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 107212987154456) (lf 1204363) (lf 1204363)) (node (lf 18143888220177) (lf 105561438453824) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559197) (lf 138005219033192) (lf 12953559197) (lf 12953559197)) (lf 1957999)) (node (node (lf 2885804043) (lf 864791188510081078) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 137998105378828) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 6493992586751244533782) (lf 630859) (lf 630859)) (lf 1040507)) (node (node (lf 44531361898505) (lf 711654505045000216) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 1130538756467507222) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003847) (lf 9076861023945032040484) (lf 65426781003847) (lf 65426781003847)) (lf 3522845)) (node (node (lf 100066162565254) (lf 864777998195752990) (lf 100066162565254) (lf 100066162565254)) (node (lf 135801968320663) (lf 1062946279485440048) (lf 135801968320663) (lf 135801968320663)) (lf 1925351) (lf 3539279))) (node (node (node (lf 9463472261) (lf 878297595318222876) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 137997836312584) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 792708304429383688) (lf 12953575583) (lf 12953575583)) (lf 7449976881)) (node (node (lf 81000833945388945089052676) (lf 8322187331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 1130504671069667342) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 1071939182069088278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523849825)) (node (node (lf 97316511015053) (lf 98964368424984) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 10402725920) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608356753915930) (lf 9076861042636729712710) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260711)) (node (node (lf 1269787) (lf 819749698503360556) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1130533261190987832) (lf 106115288719541) (lf 106115288719541)) (lf 7315693605) (lf 3318163))) (node (node (node (lf 2617368583) (lf 918841536971112478) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 85221278220296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 8707691942095406694412) (lf 106115624304824) (lf 106115624304824)) (lf 663601)) (node (node (lf 6346382602072256233604) (lf 79173158895632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 1130504671472320532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449698375) (lf 891809487940616224) (lf 7449698375) (lf 7449698375)) (lf 3350935)) (node (node (lf 12013723795) (lf 711654511353249820) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 90170356203556) (lf 64325255864341) (lf 64325255864341)) (lf 6510321693) (lf 3473719)) (node (node (lf 85837127663781805736280076) (lf 819750796135940142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1007679) (lf 1130537660042870852) (lf 1007679) (lf 1007679)) (lf 7449927751) (lf 3424627))) (node (node (node (lf 1122313) (lf 1144008874291871788) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 698136016963354636) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 7674674275065304383502) (lf 1630279) (lf 1630279)) (lf 69826975031351)) (node (node (lf 96217938927759) (lf 783705508321542160) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 1130500273559961622) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 1062963868517138464) (lf 6510223437) (lf 6510223437)) (lf 3375377)) (node (node (lf 810733704834072708) (lf 85770229153820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 1071947981182058534) (lf 31339772796967) (lf 31339772796967)) (lf 778271) (lf 3547567)) (node (node (lf 105014031999119) (lf 98964368703540) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056363) (lf 138002668781648) (lf 2056363) (lf 2056363)) (lf 16040943819) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 878296495001272336) (lf 286727) (lf 286727)) (node (lf 8191210140077751713934) (lf 864791192335286326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 1098992668690514000) (lf 4362575917) (lf 4362575917)) (lf 8389500973)) (node (node (lf 1188963496369373188) (lf 95663954616366) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508041) (lf 738675560435449868) (lf 12416508041) (lf 12416508041)) (node (lf 14027382981) (lf 1098959680723746836) (lf 14027382981) (lf 14027382981)) (lf 17114783927)) (node (node (lf 783705509597364358) (lf 819734305340571664) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 891797948437413910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027423888) (lf 1108015258624950304) (lf 14027423888) (lf 14027423888)) (lf 3195157)) (node (node (lf 47832447000599) (lf 774706003769131038) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 828759098861748272) (lf 30239992635415) (lf 30239992635415)) (lf 6510223393) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 112163272884248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 1144019866924875840) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1108015258624950299) (lf 1564735) (lf 1564735)) (lf 8523735087)) (node (node (lf 1155085) (lf 105558888177728) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 1130538755796418572) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 6789194535126662774806) (lf 1679437) (lf 1679437)) (lf 2056427)) (node (node (lf 44531361882121) (lf 783713199668314136) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783085) (lf 96765278027808) (lf 106114751783085) (lf 106114751783085)) (node (lf 12617996332616565440534) (lf 7674674293757002055728) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3490079)) (node (node (lf 18143619768329) (lf 86869740797982) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 1130537658700693552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925315) (lf 3408215))) (node (node (node (lf 11074117765) (lf 918841536836894748) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 137999849668635) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 8707691939896383438856) (lf 12819226783) (lf 12819226783)) (lf 909361)) (node (node (lf 112710479093899) (lf 13087244384) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 1130517865209397262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 936838887815544864) (lf 130306155323533) (lf 130306155323533)) (lf 1024097)) (node (node (lf 97316510998665) (lf 105559559241752) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 134150821412896) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 9076870070726705397868) (lf 1827019) (lf 1827019)) (lf 3457325)) (node (node (lf 1286299) (lf 918828888426643500) (lf 1286299) (lf 1286299)) (node (lf 1515703) (lf 891820488761327684) (lf 1515703) (lf 1515703)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 9597689991) (lf 107212987924510) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 882780298318929928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 675618016410648590) (lf 581699) (lf 581699)) (lf 9224480056519836713138)) (node (node (lf 7527046286980976582788) (lf 702640715028725776) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 1130517865612050452) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879407054918) (lf 936849882931986464) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 3178761)) (node (node (lf 29139004497941) (lf 774704906136551452) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 1130504672680280102) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3277113)) (node (node (lf 990878240020267148) (lf 95663954772014) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 108862053875782) (lf 1548459) (lf 1548459)) (lf 16577847527) (lf 3342711)))) (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 100063880331318) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094074909) (lf 129752774836328) (lf 4094074909) (lf 4094074909)) (lf 130307497500845)) (node (node (lf 1122439) (lf 918833290969448500) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 1130504670935449612) (lf 12416589961) (lf 12416589961)) (node (lf 14027382921) (lf 9076861015148939018260) (lf 14027382921) (lf 14027382921)) (lf 2023669)) (node (node (lf 1187857) (lf 918813497142902800) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 137998776467478) (lf 1450033) (lf 1450033)) (node (lf 133055068520594) (lf 7674728330355460833316) (lf 133055068520594) (lf 133055068520594)) (lf 3424537)) (node (node (lf 84022336846697872777953286) (lf 810734800788160542) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 891809493645049904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 827459) (lf 3391821))) (node (node (node (lf 2483101701) (lf 10939760664) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 1144026463994642508) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309039) (lf 1130538762373087342) (lf 4228309039) (lf 4228309039)) (lf 1144045712696983726)) (node (node (lf 24740152582149) (lf 107215269396544) (lf 24740152582149) (lf 24740152582149)) (node (lf 15772016811) (lf 85221680873486) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 8707655918795945803798) (lf 51132727140421) (lf 51132727140421)) (lf 2089087)) (node (node (lf 44532435656713) (lf 86869740339224) (lf 44532435656713) (lf 44532435656713)) (node (lf 106114751783057) (lf 138001057775648) (lf 106114751783057) (lf 106114751783057)) (node (lf 778333) (lf 8781713125362212110384) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 31338296188949) (lf 1144001175227432990) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953558553) (lf 891813891691561016) (lf 35737953558553) (lf 35737953558553)) (lf 8929278100447367282850) (lf 3539287))) (node (node (node (lf 13221798021) (lf 85770229014556) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 130852286586990) (lf 11611185285) (lf 11611185285)) (node (lf 35738221944865) (lf 792710503452639244) (lf 35738221944865) (lf 35738221944865)) (lf 7315726385)) (node (node (lf 95118293082253) (lf 139646433460291) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1071941932995690510) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 828753594659684384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162371)) (node (node (lf 936845489248239752) (lf 8322203672) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 882795697320525860) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3440943)) (node (node (lf 18143888187405) (lf 94566322192428) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581241) (lf 107762542248004) (lf 1581241) (lf 1581241)) (lf 15369543845) (lf 3178857))) (node (node (node (lf 10134610055) (lf 864785697394393132) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 1130517864806744072) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 828740400520101902) (lf 1630403) (lf 1630403)) (lf 68727329169461)) (node (node (lf 2080514063) (lf 6420241635954756255760) (lf 2080514063) (lf 2080514063)) (node (lf 61026049777679) (lf 1130533258775068692) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1107986671322202144) (lf 1712209) (lf 1712209)) (lf 3293449)) (node (node (lf 46732801187861) (lf 810733703155580956) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1130512369261789222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338135) (lf 3506491)) (node (node (lf 1302559) (lf 1144009971320455214) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 1071965573368102982) (lf 1564843) (lf 1564843)) (lf 16577781927) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 89619862355984) (lf 1204359) (lf 1204359)) (node (lf 35736342749201) (lf 918839883542921280) (lf 35736342749201) (lf 35736342749201)) (node (lf 8389107741) (lf 134150821412968) (lf 8389107741) (lf 8389107741)) (lf 130307833036972)) (node (node (lf 1187977) (lf 98966986260532) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 1130512367516958732) (lf 101166211170440) (lf 101166211170440)) (node (lf 1613961) (lf 936831191234117654) (lf 1613961) (lf 1613961)) (lf 16510779576)) (node (node (lf 44531361898509) (lf 79173159485456) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 1130534358420930582) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 8781587017975575740452) (lf 64327135043605) (lf 64327135043605)) (lf 3440925)) (node (node (lf 86871553228934) (lf 819742001921966110) (lf 86871553228934) (lf 86871553228934)) (node (lf 100617327796375) (lf 96767425970224) (lf 100617327796375) (lf 100617327796375)) (lf 1925349) (lf 3359055))) (node (node (node (lf 2483200005) (lf 774708756574732316) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 8322285654) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 6493929528659879837704) (lf 8523341855) (lf 8523341855)) (lf 1144045712696983726)) (node (node (lf 42333143932933) (lf 1144019866924638272) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 1130494775464869902) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 8781478923887937257494) (lf 59928820162573) (lf 59928820162573)) (lf 1148555359906676926)) (node (node (lf 82209907429036952849072136) (lf 95663954444312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12953460881) (lf 108862053597216) (lf 12953460881) (lf 12953460881)) (node (lf 1007711) (lf 1062950674377801784) (lf 1007711) (lf 1007711)) (lf 3326245)) (node (node (lf 10330320810210796666888) (lf 810742497369554988) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1405154423445291032) (lf 101165472481336) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7047258181) (lf 3473755))) (node (node (node (lf 1543577607) (lf 783715955963707422) (lf 1543577607) (lf 1543577607)) (node (lf 15369281669) (lf 1130480481410842632) (lf 15369281669) (lf 15369281669)) (node (lf 96716463925156082222497824) (lf 1098955282677235724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 860241)) (node (node (lf 112710479093893) (lf 810727101253746704) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 1130494775867523092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747527) (lf 1071947978161569824) (lf 7449747527) (lf 7449747527)) (lf 3285391)) (node (node (lf 82814444134824463330082835) (lf 7084261378811794538524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538930286613) (lf 936838892849070116) (lf 33538930286613) (lf 33538930286613)) (lf 6510321749) (lf 3424565)) (node (node (lf 85835946946058649289785356) (lf 810743596881182766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516147) (lf 1071964473856475204) (lf 516147) (lf 516147)) (lf 7986815079) (lf 3342697))) (node (node (node (lf 13355901063) (lf 94564442800163) (lf 13355901063) (lf 13355901063)) (node (lf 15503515783) (lf 1130533257969762312) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 1098956382188863502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 134706416615604)) (node (node (lf 96216999387275) (lf 774698309066784784) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 747682760361295894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794705) (lf 1062958370958917664) (lf 794705) (lf 794705)) (lf 3522827)) (node (node (lf 85771907383428) (lf 864776898684125212) (lf 85771907383428) (lf 85771907383428)) (node (lf 9002857884217955877012) (lf 137999850209318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778327) (lf 3408193)) (node (node (lf 86441664369572614550798358) (lf 864790092823658548) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466523) (lf 1107994370387132486) (lf 1466523) (lf 1466523)) (lf 1925227) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 94568939094040) (lf 1335435) (lf 1335435)) (node (lf 35736342732825) (lf 1144019866924777536) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058221) (lf 1071986464089030764) (lf 12685058221) (lf 12685058221)) (lf 1040495)) (node (node (lf 80396297311661228071944203) (lf 107214598225974) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 1062934733606715404) (lf 3154485291) (lf 3154485291)) (node (lf 614411) (lf 7674584207470803320854) (lf 614411) (lf 614411)) (lf 1007731)) (node (node (lf 26940249612303) (lf 810733698323546136) (lf 26940249612303) (lf 26940249612303)) (node (lf 4362477613) (lf 90170355646496) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 8707655927592038826022) (lf 47834326425623) (lf 47834326425623)) (lf 3359007)) (node (node (lf 819742003734659206) (lf 918821191845249054) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1130533260654116912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990887) (lf 3375445))) (node (node (node (lf 10000343173) (lf 810733699330375708) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 85221547401228) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 882780298318970888) (lf 17114341567) (lf 17114341567)) (lf 909417)) (node (node (lf 81000834017446539126980612) (lf 6443155523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 882790748645785614) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1098960780235964438) (lf 112713566560397) (lf 112713566560397)) (lf 8523849793)) (node (node (lf 114908697059469) (lf 864791188308672536) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691405331) (lf 16845176864) (lf 3691405331) (lf 3691405331)) (node (lf 1827037) (lf 1071971067906293840) (lf 1827037) (lf 1827037)) (lf 3309863)) (node (node (lf 237595) (lf 864785692898099244) (lf 237595) (lf 237595)) (node (lf 12416639157) (lf 1130534360702631992) (lf 12416639157) (lf 12416639157)) (lf 7852564549) (lf 3375457))) (node (node (node (lf 4764852231) (lf 89620801650718) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 9076861010750892507148) (lf 106115624304816) (lf 106115624304816)) (lf 111830139851395719213236274)) (node (node (lf 7526974222789667537028) (lf 5829873768000938803216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 882790749048438804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5033746447) (lf 936845484885409824) (lf 5033746447) (lf 5033746447)) (lf 3449251)) (node (node (lf 14161207443) (lf 9371657643955939688476) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 1062939682415673380) (lf 64324987297813) (lf 64324987297813)) (lf 6241820749) (lf 3506487)) (node (node (lf 85837127663780156267462668) (lf 819750798014988334) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 1107993270875504708) (lf 417835) (lf 417835)) (lf 7449927719) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 810743601377476654) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416508069) (lf 1130481581190922252) (lf 12416508069) (lf 12416508069)) (node (lf 6912925767) (lf 8707800029585975410702) (lf 6912925767) (lf 6912925767)) (lf 13798732086116386390070)) (node (node (lf 96217938911371) (lf 7084360451406527102992) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 828744798566572054) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395921) (lf 129749620686880) (lf 53331750395921) (lf 53331750395921)) (lf 3408145)) (node (node (lf 98966516703364) (lf 85770229170204) (lf 98966516703364) (lf 98966516703364)) (node (lf 65424767508531) (lf 1130534359494672422) (lf 65424767508531) (lf 65424767508531)) (lf 8523603999) (lf 3178821)) (node (node (lf 122606218043535) (lf 98964368785460) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056347) (lf 1062963871671484496) (lf 2056347) (lf 2056347)) (lf 16040943787) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p22302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43e585928db71b6c3c14e31991238be0d68cc69c5b028409e81069b8f08e402c85e38bc6371a045c5f90c2902260448001011538ae232803108ed38a62fc86309c4f1c543904db99b721e02712cd1709ca31e2711c2390bca09aa710c451198d36fe11c81ab070636fc0444e1f8366331a70ec2e504d1386e171810c9c33112c2c082029bdf08e46f74e178faa17d2168c38306ba369c6fe42cb85a20b2c2004e158f7a1cfa709c64b1a29384616980e1094e132c687803108e9383e00680150b6634542db82d31a1e132c0704e0d8b6617d2705c5e70d1a169431b4b5b82b20f340bd4b579b621f3a17fccc7021e00b464481590062343c23685e100522d6c5ab812d0232342c63c80a1004e090c1208e0b080207f417f8de29c170b440f08df48cc30b9c13445cb8cc2172c2d741a98352331a704c1a7198d381e1c48dfc9c0b12242fa85b71a1d1786017802b18b1148e2f085230905380e6fd805b0faa021c1d3c7bd0ddd0e961d283ed074d00de11b80369bfb08e46fe4e01802200340ca4dff847209a46de80869bfb176c030826a86f31a1c0cc437586f20f941ba419d8a8214fc22286b48333067400b819899ef1a1c67b461b803a031c3e446178c36165c30b47f58fea1d1e3ed87469bf717642fa4df9853e0bda6fbc5cf04b937d605080dc9be711041cf4df182b2065a6f7c73901e209a26f6c6a3021537ae21e845c9bd3171c6bb4249846e00cc15f82489bcf05640bd4de58142041a6f1c0a10205378605080e09bbf1b044a5415f8392057c2a94ddd8bde09ea6edc1070552028416f4dd98662375e1e784609ba71b1c4a44cd599aa374a3b8c3e10efa1dc23adc7e90eb5375623685cb08f5374e6e88923041624b26e8c211043a256a6e7cdcf1ba208bc10c89289ba3373c4968217128d373e108822b0452266a0f5c1c703d505fe0bf822f045608944904dcd839a071c06f4dcb814204126e4c2410552009a6e3c38504d5371621d84589b8700642d747e185fa18c2399c7330fb21f826e0c23f0bd616ba691c05900b6348a6dfc26b1b7b18cc3734dbb810a1cbe3978db98fda1ba26dbc6330f9d36d600b801d02091fce3f987a38fd21e8a331c5af0d4a198c2a94db388ca11d26d8c7eb0f0d36be2a18551099d36b611b82489b5709bc3184da988ca16dc23a403786b216e401b824a9b4f0edc39c87eb0ec5369615380a3020536260ac81769ae7080c22584470215039e2c0844b0d6d038e071800f01cd33ee0e08431030607da67cc1c1086603cc0fc42038392080a67ac57b038208440c281f50a52339636f872299bb1aec4d64cd58456089410c891c99a7254435d8952992b118c5138c718d762892231c6c30d9228ea111c9510d92251a0bfc17f1246088c4a3417f843a08a44ba417982f200440bf446188c60f8c23046d58dd2199e00586d50da501fe03b807e8a8b1a8c34086b50a8a199a39bc3271ae51c3e3e186d78fd21c3a03fc46f0bda1212003c05700b2016c02a810f00fe048c092873719aa31c464a8cdd19a60bec36b85d3000d33162dc8248800f33d4003800104fa0a0c6628cf919c91b5e0298cf5047e001c000828304f6339413e839d198a33ec2dc85d70dad33562378123024e0164029848d1b16335267cc5b90daf17d43e887d30daa1b5c397876704920ee4159844d067133de22286b299e70d0c1d04cdf8fd61f3a668c15903351ae635186b88fc71f643b3473799be0dec0928123024e016402d805500a6001c0008cf318e2337466982fb047e09ec2ca859d0ba617ac13e8cf919ea33142dc87370bea33443e886d50e5e092415982bf0fc633da66fccdf00b2048c093848d19a9337e1bd81250246049c02a80531b12123466f82fb18e5368e236823d009e009a3f1c4c10c291c1e3f687068db71b6c3f14da195a22b3c2a94d9f9b261f426cec7bd0f05364e3f6872e9b0b012c1b6817a8e6f17542db8007000236142fa80b50fae092436ec6dd0e6d02960e680a48e3f364c38f4d9b8dc21c92004c5d700113666351827b0bd617bc35c4cd199e236246684d97847e09ea6cac1590329364e3fe87be9b230a9c1854d8f88de12126c6c46f1b1717c42424d7f838e35fa6c4c23f0be209ea6c3c41d08bd1bee3f286fa9b0b175400447978ffa1e5a6c1c7ed0f0136063df87a58ffa1e923cdc7150f811b86370879a8e8b1fc43a247ad8f8e1eb236fc6df0f5135fe2b5841d03d535f63c187bd0e6935362b58d4c8d671a8c3594009801200042db84750bea35ee3c087ed0fa135e60e481cd020935de2fc86128eaf1d5c3f487f29aeb0a9c1844d73883611626b8c0d703d535be1208243080135b615382dc8c6b10a431a4d6b8dc21c0c09a47158fe21c526b4c24d083e0b5a102c1010409057e0af82029acf142428d4d65882a15a46a54d638a1214a26b0c607058d357e1a18d5d854e107c2004d5b837e15a40ed47c983d6079c210817a8eab0bdc1ef838a8c6b0cf41c546338fd61ce2085c6330b3a18d2084c109002a042a372c6e50ea91b4636887c90b251d463ed87508e971ff43a54d5982b2009a6abc1c904091fbe3f887ee9aab1dd46a9c7fd0e3d1c9e3e387268ff71ff43fd4d5187ca0e826a7c3c9083211626a6c1c701b6108c0f546e38dc61c6a6a5c1bf0162077409a87150fe21bfa0f4c1c703d1) (ReplayFast.packedGroup 6 0x37da124c5bd0491187e2be8cf88a2b10ec39b42b184820ac2287c6a30d6911ee35186b683cb071c0f241e7838e079a0f6c1c703d9097611e825c88e311b423d434d84860d32152c4710a1d081e0e482068403072410040e78d46039a0d4c3f507de0e8202fc003012e0a9468881a900ca342400182851a16187c02f8c79198e344c034871b0a2a37ec3e987d90ece1d040cd801d1cc2041a3a0c2a51a2206a40328d0900060a1468582871a1a114430f805f18f201a41bd826d076a0ee4083834f035e00740bd8c888e37003c008810704da066a170c0f5004d0a96248800284d7176c11c82a504d50b6e16d83e705c1187e30f8003193e018c2488d108a4314f41f085210f71187e0018491035111de2fc8610870317641c08cdf1bf506a623b81a8847711046af41a98352343411d8d110c3e3912369c71b07c214863e3876e835334243698b571a1a000c0d485208e730acc05d41a99912000c035823b0e7206a468d47399a26344423385151bf61f3c3f587870fa61f643b38523193e000c035815903360dec01f8cc708a21bbc1da42d18bd618b20d4c2d10352327a168c15905a11bbe1a7817a8da71b4c5ab8d088da708ec7218d0c870308e439c8e3f04d50b461ce819a847708ec68882d11a12187c1c08d0c8c3f14540018d130bb217d43e787eb0e72178464f806902b23902290c2851a1514560018d130b6e39220b8c1cf02e108ee11d847780060a3c3774475828204121c0c381193e13245ad438180060a3c68582391a26176403486951a3216d46fd87cf0fd61ce4135826906f60b8c1728c790336007404b810686ff066c00e810685a3344c00182850cb2342a11dcd0d1912344c68885d916b22d5416887411a1e16dc11d8d0906ae37ec01c84670fa21f3c3f687eb0f021e1c23a8477090614542898577093a14f43d4852886af178c152cdb70be908ee64487411a1e343468880391a2616dc00185d908ce2d645aa82851a16187c68d85f50fa21f3c3e987ed0fd61f643e587810da61e1c3b3847508ee120c2af849d0a26148429e87b90f8e1dbc71083b907760dfc1c0867b06ae05941f0823b00160a942c94741892e000a168cd110006322468682d11a120a14377ce551a150b4668984c905a2399468d461f8072344c2db85d908ce17d43e887ed0f0211dc28b8e648c3715ac30d45d58d860ee217fc7f10f4109ee03c8d8c800739546858c4304f6000c02c87e6800709ec0018c431a261bbc64f861f05fe346c2eb8e2f00ee344c668837b0726342411c874104d50bfe30f80030dde327c03b827b18860e5417f85d48c3f000c68986f10c3e1dcc68487d70bb6381262cc46508ed1d063a087730fae17d42da8d148ddf310c3778e090ba91bbe13d8d130dde1ef439f861f1a12381c5adc6931a35187e5ab827b800611bc6218d8b1a1a09ec6218e1f0bab000c621808700621224687427b800639546858c431a261bc413d877300b2015c02a87d71a12327c63c82fb0e12187a13dc0031caa342c68986f10ee61f5c13d861f1a2638142ea85db1a2e19fc684478b847209aa13dc6ef0f7a1cfc37887730fae000c6898c9f0bc2342413d861f9ca6346a2f0c2390bb638ea13dce63000734440018c4300b6344c3c58c9f18b234246ee827b06f6388c34a87411a321dcc3eb8e5684f7000c13d8c4300b6344c2ec85e118f2187c70787cf0fd637bc0428029005a2d6c6444e0f9a2637ec2db8d0f009238e26eecd110006344c37887730fae395c68ac6951a313166688800316af39541418d0a8f171e2c68d8d110006310c02d8e551a1613243f3c2831a111e2e6888693000519fe17e87088bc301bc17fccd11c6109ee11c8c4300b6344c2ec84671caa342c0448087005200c42f08d0f1c721f443e787ed0fd61e0439c8def1c1e09a463c82e31c59000e14b8d0d18863954685800300ea09ec3b986f11c3e0bfa30fcc590bc21636088808485ff016c17f427b80ea08fc68985d90fae1f9c70887091a3637ec706858d1a2a187c13d85eb0c7e345a30fc37b04ea19fc714861f1a2d1c2603a823f073a3772001c2971a1a310c02d8467193e06ac3c58089010e00a400180310bc2343c3848d1b0a462d5c71c4709988606ac11f805b08ce395468585ef0e1238e43e887ed0f02383c13d8e1185f60bf47124e0f821e39546858c431a2600547078e111c251c26087837b04da38e43e787eb0e12063c0f780ef021231e271cc46d1a2617646fd8e0d0b6238e468a478b9886327c689805b08ce1bc43b9878b0fae148c68d8dfb0b6a39963478d1885ff022417f80869cc717b4242c46f090939861828e608cc308e43304d8b80a601646c58d089cc3190c68b448580f2121272fc53d0f531ea43f487b49cbb176c70e4e5b80e6363a72cc1250109395e2da8dfa9cab19646894e2f991200b471780869af735ec6fd4e538bae3812728c1b106ba369a727c451077139362df85170ce1369e1c28da70bc5392e00e810c9c83019472047698ffa1da41f04e49892e343a70ec2391c3916962d286309c8f0e0c7114e459912390e0d78cc69c83388c71fc37b0335165e2cb86309c7b1fac3844e3b870609aa71cc4cb08f5178e11c85e29c6f16842d180269c2b0b8c08344c988ce0e242918e231c2a1e2225fc4c9097e154a71ac453077138ce34085ae8f07)) (q (ReplayFast.packedGroup 6 0x121469285db017601341c18cc10bea05642d885b90b6a34746a4836d04ba37bc6a6817c817b121469282851892320c6a285db0b1a1b9c319878f1c2e34c205dc4851a4a05546a282851892320c6478e1f1a72121469280bb00aa00b40d8810f01061b9c3198e1d1a621ba46c980371a3a091c69d8c430b9e013c1428c49005a01540d8810f01061ba437c81491a0e317c0e7809b017a129c2384247850a312470f8d39191e00b46418055036202ec0878083074e1f543f841d5890a34940aac5db1a8902ee1428c491906342c6478155017611341428c491c3e34e40d884851a4a00b4641805501061bb41d387e30faa091c68e81d51a7635142ed87f083ab013c0ea86b4848f1bb43f18285189206c41ac83ba83ab0d3c1dd4155817638541988d308177323c1428c491c3e34e40d884851a4a00b464180551c46162c2c78e2f1a82047404186e90dce364c3198e1d04d21e2c69882e305d60bb41be8339056602ec1238d1c81770a146248c8f005a12146928e1f1a72320c02a81b1023a020c37486f90472309c61482b3059a317c04d80bf0176199c25584b503aa05543b884db0a7938be7118d450b6e38962498d3a848f0d641234e23991e0a146248e1f1a7206c40168c8300aa388c68580829c4712146928d451c43176c6cb4e15991e38546a24e1f9c3e323a707ce0f1905387e1428c491906342c6a28e151a62121469285db050a31240168c8300aa021470bc3a70faa17d42dc82891a3938562428d25050a31240168c8300aa384e08d87cd1c231cfc1d380849c1f0a146858c48890b12146a24e09829a038a063c04508da009c23880c702f938167278d38998b1e9c2924485890a33126ffc5b5005a06c47014df78b7233e26f7c5cf009e11c2158c5ff056112166a28c83090a0a14624805504fa34740178d8c9bbb00c40434485890a09f468e44859a8e17ac2dc8ddb090a34f26edc3a70faa37ea6e8cd970b1b00ac02a858c9b4f05641b2817a9a1b34340424d99894e36ca6cbc3a71c2d35866b08d30825f04bc6a04d0f850a343c6244d8d9a1602126c5c1a3010d35c62db8d5e9a8f351c31f8d449a2f0a2468b8d389ac304b46834d5f98b236cc2af850909761db439b46618bbe19826a8c5df0f1d346e1ad8d1a9a97170c6d94d138bbe00ac0888d129a37170412547d38b861f4a68cc06f1bb5345e1428c491a2b06cc683412f825e341a689c2ef1a2302146de82689a1f06b46834d0d8246341a685c1191a0d34261428c49034e341a67cc033056e36b266fc03906b2092a663c06107061e2a662c6591a610a166a284991a820a1432d8d30993f1e8c3a047eb8cb63502247c48f1a790a1614284911a790a1624c8d41050a1364641448f89b23502142c285091e34ea142c28b1a3a35142dc87eb051e34e41428d250282019c2458d3d198a019413587cf07062d6c660801d0701310e32b8d408fd7176c1428d24891f050403382851a8a349464f87eb0bb6317c00e8cc50fa21f3c6c18b5b0f8e34f42478d408fd7327c62f82851a4a176c3f58d410f8e360c3e88cc48fd7050464f8c5f050a0a2c68e80330b723494033848f1a7a01943f58c43070233023f3c3830fcd327e6638c9f1a811fae2db87ea998f052c03380a1198e18fc6a34cc78602041a662c28b1a3a16e42fa4c9f80ce196c69886411a8e32261808e2c98f318cc5ad86b7003a38fa621c5e500ca08e423386331b622d6c35b84830132062c0054b5b8bca01943198e1504d12d6618285eb1b2d0b860ac82e11be106963e88d8309ea36a20a9c153034a063a157c2af0b5d16762ce86108a43196c02f41d3887a117a0e8c1d103a614822f0c0610bc12d5e21d845c96ab17a46c741898312199a5a9c44b0ffb16046ab47f18b6e17d23f6c37b04d51fae3e78dfa8fd317e42e547e78b6e09aa3f2c5b50be91f1e01a87c68fbf16fc62c47dd883a07a23edc58b1b65081e2c082068fb32d445a985528faf1b6439f47d3896636ca3e6c05d1cb91f2e2ed82688f93354422d47c7896636a23dec0c1004d1eee2db8dfa8f73251c496820d12451ede02c8dfe8f6b071c3e447b38826352a1abc5db06ad1ec602c8da68f5308fc6cc47a1882a35823cac0551cb91e4e02c8e508f1f016470e45cb88da172a264c0650991148e23385228f1301947234787846e33123c0c22b1ba1076e0df81da83e707040f941f9838207e23bec56b1ae11ab634d86ac848f08dc123424b846e092a0eec1bf03b9077e0df81de83af06fc0eb41d9837e076231ac3ab0c6907ee0e081fa83ef07040fb41f5838207d2132c23904c9120e233848284d308e413442678472099a102c44704091ac634e86b082af1df40ab46f58efa1bd23b0c77d0ec11ca63be87288e3b1df438e47118efa1c42367c7c70d9d1dce3e387948de31dcc37846d98f7a1b623b7c7bd0f111db63ed87928e071f6c38147678fd21d9a382c7f10e091bce3f886f28ed71fc43c7471b8ffa1c6a04fc7fd013d1d663fe87588e571f9439546f98fda1be2005c7eb0015197e3ef865e8ecf1f7432f45938f9a164a29ec7bb0a791d063da853c8e6f1edc29e471b8f6214f2382c7b30a790f863b783e08def1db41f046f38ed60f820abc70502ad027e379809e8deb1bdc04f46cf8dea027a005c6cf00151b6636c800a8d6f019471146b5847a) (q (ReplayFast.packedGroup 6 0x123a685c5510396150c0e6823f004e11b423784d30ca62a7c5e98beb006a342c5af828114ea303c092805b0bb216dc6cb80849a1711b45e98035038e0adc43a88390166201e607880708de2fac3c38735012e0e9c53a8d0980b60212683c46d1a0e0aec43a84b90c9e2f3a683c64f153533e60e581cd10d621a40134cdf85722a1a660c18503e9317e05c81dc83ff13c42ac80b903ba07fc62f47798eb61de22a9c6a70bfa154a651c241047e0c1a647c55d089d3226113822d11a5320e1b68c4298bf156439c4c498aba089462243d58dc21eaa164c4430326080206bc0d703d90b1616483d50589311620980b103b91fce2b0866f0d5a1fcc6b34c438b9a097261cc26d0749079e06881e6986b10fc22e41d585ee07542744c2988321172613c7690e860b0a5acc7f705ed249e1e5845c90431a1c28747f78e4e1d4a3abc41d09090d863ab83608fd703446bf47df8656117a3cec29f062a0b1a3b8c60d0aca1ab239cc49d09751c3636c85928e0f0cd422f46f586621182372c0cb0186009a367c75b0e45163e2be858e8b4b09341b842b588360c9c15a459f893a13a22c7c0f303f5161621c849f878a1162242c439078a1172227c16703b50eee21f845e87670cbc15ac43b08bd0a160c3838a846b0cf43b44231866e375a0eac6e50f3906d60ea81b483ff1db438c41fd8ee61fda0f7c0cf03d5075638a870c83a309b4183418f8e061c920c4c189031e01940318c34831f062462280611871062602b805900b6328a0bec5c319f1054e0d88cdf0e5e02220a8c06f1ab1031e2f28268817733e40928dba8017351c1428c490016014c02c805b1a4a34f42f58d8e8017002c2c78d3c801735141428c490bb2002c0148031005a00ac69d8c8f18be031c6a285d9050a31240058029006234ec0168c8f0056317c0a884830f9e1f5431983a7077602ea0a8cd450bb21dbc3ea80c7856a34742e78d450fca35241b680c71bdd04be1d387d50fc9031e12e80db02f102ee0ea812f0111002e6a285d908ce0ad468e80bb1a8e169437486e7074e18cc6d88e3d0faa120c1dd80c700161f2c6928071060a09fc0b88d3906f61f946a480bb02fa07bc0a9818f191e05446c2417d904204344938099031105c60388b5880170ad468e8d450b4a1b9c6d885d90c66120c1dd86ed0fc602ec6a38d07001634940388b5904fa09fc1bd8e051a61002e6a285d9050a312415a8d1d0b4a1b9c6d88483018e147c31983bb0aee1bac3958467017603a46a3861d184e30a411c86b70f1210bc1c3818d031634e40058289093e0a84698812d02e207440be4171893e1bd4367879d0a7a0f842748585089e08d2063cd07017635142ec82b51a3a16943738db10906330431980c71a4a1adc1bd87cb05c607f40f7806f0dd21c1c375872b074e1f541dd81711a72334464782891a6207fc0cd8c5f198202ec037801d0b3e2d6a0ffc1cf02f907f60378e4b033d05f61428c49025a0c64118417185c618cc69286b706f602ec03782851a8a176415a8d1d1a8e0ea43f282991a9232242e68c5f021605c40cf81fd03fe143a0b8c0bb00de0074008815102b22d6c647833304ba341c1a78170818f02ec03782b51a3a35142d286e70c6617646d8848307760e9c3ea86ed0fc61bac39586e90df2351c5ac830504fa09fc6988d39018e323c0be801d032204320bec2b51a3a0a146248d450bb21f946a485cd06f602ec037847d1a0e11441d9834f025a05f462f80a1020e368c09f849a82fb11440e7823103de043400780990e720972063c2b51a3a35142ec83a70faa1f946a485cd04fa02ec037823d00960db40ac8ddb04ba16dc69d846d018e372416e842302f90eee15a8d1d050a31243b887df19820eec13f84848777349435b837b19a20eea3efc285189206ac0c38d390d6e09fc6924771817601c40378d251982061c35b45a5850a312404280871a2e358215acd45017603a46a3861d050a31246138c29048a00bc2c78d3d00b60ad40388d25052a0c3c26d85a5010d136e2dc802f0dd21b9c6c986330f0e092c3e5840d053e136a2d2c0bb00de342466042b5850a31246a2858f1a7a176402d802f0176169462f86f70ee2349415a872d0e6a18cc6d883a70d6e120c15e8085030e043c63c8cc08ee30a14624805b0dee34c401782831a721dc468a82bc8ee316e46ed46f7805e04946dd8df68b4b0a141228d450176351c0508c891a620a5418281070b3f04fc3f5458f817601cc5aa8d46857b021c0038088856b35141428c49005e1e1c15a82bd0b72092c6a380bb01d218746138c2900b2136c39f83a71a19136e2ed80590f961e2c19e842f09870bdc3a886f6896b112c2c0850e895710bc14f86f30e9a0c5417b448f8a2e1f7a242cd151a710eee6878c8e85db00c470142eb9b06016411c80310b6e199c62c8db3093e157c27486e10e6d07561428c49074e021c0188e24817b176c2fa40bb850a31246418055017634ec0188e0f010a0e9c3ea81d50fe2351205dc4851a4a0a146248c8300aa309c61480bb1a8a02f468e802f1b1a091e2dc802f0bb6015437486e71b2618cc3c3824b0f2a1f2c3c5833d081a0bac17681558ed21d0c16340bd8176317c6418def0912130c24740bb890a34941428c491a8a176c641858d0dce18cc02a878b074e1f5405d80bd1a7105262cf85a48177) (ReplayFast.packedGroup 6 0x1f4c5ae85f90b9201423e9c7d302f911e600285f9039a072c2378495047e009c1fd83e90b8e368c16b84790c2926d60428dbd0cc11f4e6be87d2892b022c1c980090396073454d8a7117f62dd424a8bcf1b460a5224ac059024a00ac25980850dd21b9c6c186331b66162c3c78269092a2b22045c3930012022c3238c1290eb2df45b684e5156921c60158031152121ae2828d788b7700bc0158a868117001443585bb0726002454d8a71179e00ac092808b16ba05f42e18735074e02ec2c6805915920bbc5ba408b94e2022c2e985e90bd6348c5ba80850dce20dc479408b8bf21724045887110ea01541778ac890eb17242fc85bb179e152c1f8862d10ea143a498c04b190523ce319878f159121ae002839300120fec1f482d710d62a6c0e681cb1b462f3c2e4848d17ce049401588f31836016c0e581c9010a1b9c6d88523032e2c32479c48d17ce016c092802b0bf221d63478c170b7e184425384ac90e30fec1f881cd039214143188105060d21ae1c98a7090ab190c5eb480f8c862fba398c48d178d16ee2e385ba892b0b8c24a46fb8cb6190c601463d8262049454c45bb8982022a1c9c659001105e60bc85eb0bce2e0a0bccc2d0bde2df2097c05b090500de2fc8dc0801304bc04a8b97025e12dc0148a8d14c200240bc803707262e1a0bcc179010912de2db85b91716013c5a6439387261a4c5d44393874e1f540cfc5d70be9013612c82d6806f0e9c3ea86e91b26360c01b8b8b0b6e1f1c5c985f50bb212345c74037809e01345a6803715b100260e581c900b6016402b8b8f16c62bec244848d033e0e745c58b93175212cc004412f87262e5c2498b8b039a072c2dd8027151a12dc5d2846f171e1264530805b0bb200d45928123025e02122ddc393047a08fc24c8294896f2e5c2498b8b0b6e2a3401a81cb038e11bc5c78695170e12645308e03036205dc56c43939726195c5cb4369899e1852127c1cb039a38da0e7cab909ca2e8205fc057010902de5c784d7172501461278614800b02dc4078b9d151a01445c5804f169a0afc0218a610052092439887350df60e9c2498b93096e049c05f8005010901464078a8d173a02dc2dd84b900a20afc5a680291b661e14378804b15b2010453080290396072415e81a3032e2bea0bcc123164901462a1855108e6134c4078a8d173a12e405b83e907f60b7402880410096298456c8179170e06c4498417982f22b641b3863d136905e656c8393174901462a1855108e6134c4078a8d173a12e405b83e907f60b740e78051053605e41b48ba50d5227220bcc1c702f1073e0e38963007e2b640e78b24907304ac25988f2901f194c32c8c0e8137026c08a80be900f071c4b181cf012223cc0958b3a8edf12e46d9463d838e258c0b789c4895b36cc6dc80848727145c4e242ef839a0724182810c85d30e4c70042bb821a368205bc4ad016e203c17482ef057618f2177cc1f0c86303a174c3e907f60b7405b81cd039608f4013859904ba071c1f881c910aa20e41748b411a9e083443842e987d20fec16e85430aa207340e580b71b46134c11e80271a0e203a05bc4ad07d20fec16e81cb07e20734177886b10ea1e641748309047e009c05b876f0c7b18f4551476f8972337a05bc875038e20e454f8b5f016602dc40342e990ea072c0e681c919f2308c3b78c1f16be0b9c174803316f22b3411f8103004e043c403476f99f207340e4810d0396073441e823f004e11b43b74cdf88da18f45eb4c2399f207340e48aa305d2043453e487590ea337c54f486b85de12b41f483fb05ba15440e583f10a860734269846d004e08fc1848495107a33e443a886b153d21d615b82bb16bd20f641e82e905ca2df241ec5510a96150c2a68ab505ce368224ac1cd03920432177c4ad07d20fec16e855103960fc42a181cd03922e745468ba1169a125415f84d308da009c11f830916c633e4177810d157112b61f483fb05ba15440e58543039a07242568b9d151a203c5a682bf092a134c2368027047e214c5b1883d04922e3c39685e500ca18cc13482e3021a03cc55c4495969a0afc0e581cd0f3212dc25c8b93171611b4013823f0929203e5468b9d07d20fec16e85510396071c2a181cd047a368c01384d3171611bc25c85bb006a2e3c43a88470162203c6d980970f0a29843788d0890e72da41728abe90d72a2453e8a8705ca0ae467c4837839a07240868d7905c6043c6884799839607344398875004d1dbe0e4887510aa03cc55f84b914f912b632983e907f60b7468581cb039a2a7c2568027047a2d7c15b879917a608f454f83e907f60b742a885430ede21cc2688495892a0a523b7c1c7106e08f43b7483d89160a523ccc3e907f60b7411e8b5f153e0adc0e388370aa2150c23984d310e61dbe0598805012e0a52256c3e907f60b746858b79153e18740e681c908da11bc5e98beb006a179403284ad16be0adc2e18dad0ede1cb2256c59904ba12b4607476f8c6638741348e1b159912b65bc846f17d601942f2846d17a600d452683fb037a071c1f885b7184634346ce876f18b236cc3e384830abe12b428485770e0a1e6427480e905ca0c1c41e80b910d5343603285e5039a072439f87cd04d2196c56682e317fe050c0814c2388da2f4c2378beb16f2019401a8a75053204941b28367010a2bb461186e91b06)))) (q (q (ReplayFast.packedGroup 6 0x29340de8acd00da043c0a2808500122e7437486e700de01c43198db116222de409786431bfa147c2bb818b05d501b602d814717a600c40b286e700da02120b2c05b039218cc6bc810900e20b8c1348b78829b016c0a38bd3006200145ff81c7039a072454f814d159a04fc06f886b094e01c46d9810916f21dfc095c2e30255053654f814717a6001452681bd038e07340a6810f023603741668b9c829b016c01880850dd21b9c27184df1b0636c46af812e828f00142498bfe825718cc134409d9af22b3204ac3fb07d2071c0e680df01c6011c16c406d82462d02002c095159a04ac04e848b013a11b40028a9f0092051c0868b7914ea02545668055023a01b45af802f149a06f40428247181d051e04a8176821b072c0e6823f00f2009a04ec06d16be2f4c2e1803b08ca13bc2a18551099a02545668237000a2a7c52681bd038e0734086810f028e29d402a8085056e1ba437582b31b06364c39580e51a9631641258045095e12a42068aed0a260d4c0b5816f02ca199c04e814d16820c3c0aa82c703e21d0c11985830e35051e1fd83e9038e073401e814705b20392086c4ef0a8615442668bd3012a2b340368b5f000a2a7c0868dcd056600f453a811d00aa0ade2e1803b022f36ec6d64095822e0adc5ce8005153e04f40e4809502770c040844095812a2faa08bc005153e13bc15b8b9d027a04340e681c900e60c94081410d8aa2071c2a181cd01c6037402484cc80db001454f84ef0aa2072c2a181cd047a011c0868b7900da368c0138bd3099a11bc6e68beb00ca179408b813b14ea00c441b4117800a2a7c0e68047039601b411e802708de05da036c06d17d6045c0028a9f008e071c0e682b7173a04f416680dc856f196c607406d80ee01cc0368a7500a62b3408e8b11021a2de460785db1b7e2eec144865b17390436086807100f205de0958acc824f06ac044410d800a2a7c023823d03960734013846f17d6043408bc4d9159904360028a9f039a011c27785430aa2072c6d184cd047a009c2378dcd0276126a04ac4d7183d00160538095159a04340028b78821b303c08b8a75024e00ac02c80850dd2360c08684ef0aa2150c05384d10f8e37bc5e9410d822e29d40158127012a29340de8b5f181e04345bc80590c82021437b84da821b025456680a7000b01c400282fb0219047e02c8084822f025456680a7039a072403384750009025627785510a86029c26881cb039a045c08f8a7509b22fac237806d09162f4c2598095004e025c406412b89b22faa08fc58d0dd2360c26c8beb181e1f1c2448bd2822b15fc0fc410d839a0724038810c822723ac10488e48127072c0e38176811717a4714405180a200240458a8d0246044c53080671571022e0968129023e29540338a7c80a300245928a85022a0494557806714b90026004849900a1010e5b084e515650026028808b047e010c15b8a99000a024c2fc85510a86133c00483fb03960fa40e6828705020b5c09583f7004e166430a43f780be2ecc1f481c707ee00fc0488ae506de201c1ac8961016623c215bc051011608fc021800908f20a0432d8bcf16ba12cc01a82b70b17170c24acdad1afa36ca23cc80b0011024e004809315360da63218aa281270024028808b050211e41b480930b16026a049c551001201440458543047e010c26783e907f60a0416b847906d20014049863c86d308fc0e581cd08de0da223ccc030c862fea049c495012611e45e3463d8396073401385990b4e18522c5c2b709ae2d82095ca99056e017a090c16b0fe5022e2c5808a813715442a585430a9a2a5415b87d881170fa41fd87d305ae022c02880090242026c12782b70c7a37dc39a8d9d02561f1c439412b8256010c04b88048c7b2b241728b74849f2d2c1728ab28137002409083f107f60c1c12783e90fa60b5c02881c7013621a441d82b701722d44441848b1b5d026e045824f00a215440e58543039a010c267809b06d302540134043839607342368043004d04861f883fb060e093c045805100122a545448a7d02420b9423781cb039a02544138026849f022c2c5863d07f6162c2a8836907d21f4c16b808b00a200242a1824f099e1be42598799108e0adc049c09310711e6642e8798849f0fc41fd83070256072c0e68043049e009c2d488270c6220f242ec2b7108f13645594827812e2022405c65b15350da61f483fb0fa60b5c00285510a8611b42cc85a706d11f4e0458051001200142a883fb03960fc42a181cd047a368c02084cf049e009c04d858b060e18f43e98e2910791f4e44284b30df3136455f463d89b229f22c5c0510727025c6bc409b88de071c0e48a95178e12cc423885d166e0824413408b9532002404581291675022e045809700a1022e6bc8b711532014400483fb03960fa41f881cd060e2b14172880b1012009c02082d700be0adc477405180120e4c04580510135125654a84d715450aee2a883fb0a960fc42a1854d039a072418482ba88f3135c5eb409b8396073454d809b056e11e204dca9b14e22fec5f3863d0396073404d847996ba368c24d409b89e6016c01581cd0392135c04280bb18261ba42c586f901362b2441b810d060a2dd2028c08b072600245fd80510c92304a028c00901160e4c5fd8a9b039a072c2378495047e009c01480050aa2150c23c84cf179e) (q (ReplayFast.packedGroup 6 0x92c30a835f0b8a2f6a0e7cd830b6e05f45708b5102a6123c5d7869517e505f62db8465037a016c2ec80850dce36c4241817d0d3e1a8452282370da1026e00281c7039a2e3c02d809b0256021437483a71b06364c3ea81650316039425b8dfa8317129c2658da91715059600282b305aa1e1c5a6412b838e0734095409b80b600140e381cd021e026c014803101be132c5c5409b821e00140e381cd0136037c06e84a709960acc16a8b8b1b522d343c280b78dba1e1a04dc10f0bb2292405381bd038e012402384b717162d3404d80e305661e1c39687351b6236742418db3093a15dc27a8d708137001426384fb172501d6021800500ea043c04d8b8f1742016c05b802902c902de5d08147016d05962ec8a49014e00140de81c70092011c5c58b4d09ae2e4c26380e305661e1c39687351b62367424184e109ba35c204dc10f000a15442a585430a9a046c09886431b42300c0a3800d1af101d6021807502ca203c0538005037a071c0e6805b0bb2021437486e71b06364c6d884830c86293c0c5817d17ae026c2658787056603920bec5770b6e196c0be8db28317293c2bb80a7037a01240238bd716c216dc6a5865b02fb12746af4179898e132c5e54165800a00a4018802f0c86026e0e381cd17ae026c5b0407580ea010c5d08165039d04ae014812a82cb01c405b8093827e35e203ac04307f60fc41848075171e2e842728093157104ae018802f17162d3404dc4cb05aa0392049c1c9016e04fc084407b80b20034014883680eb01d402c8043014e06f43218a4f00f600340148047010a2d8412382ba80f7190c5278059014e00140de81c7039a1bec263814701ca04fc16a8acf16c200bc123808480eb082c5b140438012010c038807500f608cc5b1407b8012010c038807505f601ec049802b06d22a32049c00900a6014404286e70c661f2c311800900a6176c02880850dce18cc3c58db10dd20fec1f88071061201bc074807d037a07245f78b15149e119c24185770a3e062c084814f09de124c1758bd680f700240298051172e2a6c5ba8c13005626d203ac043000a17e4004806f00e20bec029805100f601d454a8b6d160e00ac04286e70c661f2c70382e300da2fda03ac0510012014c17d804300e201bc00285f900ea01ec04986591519024e00285f901d200ac04286e90dce0e9c3198db10faa024c57b87cb05c601b458d8e570bc62c6434a8b0081271764241857708ce13bc00285f90c3a06f4291851f01261f2c35b82e3031601b452982eb09262f7a049c65916c501ee5f38a9b16ea2c3401585e50992021460d86e7025601b203ac0050bf20024021806f00e20bec03d807517ce2dd458684c900da306a03ac00900a6003402880750e7e0e9c042802b005a024c540407585f6010c03d80050bf20024037807100da01d45b68b071c0e2fda03ac009008601bc038805300a201d401580850dce36c404d865b16e22c242648c0a81372bec2918ba880f70024037807100a60b8c03d8be716da026c3e5407b8012014c028807b15362dd401585e51a2101ee004805300a201ec04d87cb0177196c5b1409b8012014c028873f074e0214044802b02c901ee54c8b71005638443e5407595062a242648aa480870bec0218be70cb22e3a021c04305f600240298051013601ec03a80bb0056021437383a71b621f540be8ab902f2190c567417980ea2ab455c861d0cb605e20bec00900ea136427281790cb22bea0bcc053000a172400c85230f7605f412f8179000a2f2c6018c0b0bf2172c72b8c0682fb097c0bc801b000a124c5eb8bdf0bf218b43408dc0817717640de8a3f14fa07c437486e71b0636c424184df09c6136454c849310e235c4548407b80f621c40158a7d09b2124c54c407b80fa002403d805300a2072404286e70c6602ec0be8ab4817700240298051010a1b9c31983f107f60c1c03e807b039202ec5b1817d8d6e0dec0cc40bb800a152c1f887cd10ea17e4085806d0a1d026e004805300a22e5c54d8ac900560214373863301362c3403a8b750bca1e3a04dcac900120bec03e818100f600142728c130bd617e46d5404385f60024029805107f60fc42dd80850dd2364c04d804304de0c1a04dcbe7171e026c3c38b508087002403e829504ee014c17d80bb02fa010c0e786f706d105f671480048177002403e829504ee01d402880530b76001404286e71b621ba46c98019172e2d7454d8ac9161a05f405d84e50a462f3c2e08c1318361fa460b41cf839e2e3a17dc3f1001201cc1fd8079060e01dc0298051000a022c17d8ba116c62ae46898a8c85f70bec567864315910bee0f886e70c6608cc3ca8d51182508ce5ba820b8c862df20f8c0890b1a05920a6c071029905de36d8e4c82cb2a140d38a82829b07340e482fb0205051e2638dcc82232124105885e813b1364564406d8bce18c2002c00517fe059404e8beb00b6051c5e9806d16be00ec0e381c90222021c0428781168104460368b5f181e02745f5814717a6170c6ed409d800a12345ff406d800a2ffc0a6814717a6303c2db85d91b2e0274036804114ea016c0148084813b01b40208a75001a011c54f810f02220272036cc0f000a2ffc0368165893229d2036c00517fe01b40a6c48d17d501b62ec814717a616dc0a68dd1014e051c02d85d917a600c4232800517fe) (ReplayFast.packedGroup 6 0x169202ec05d1c39055e0e18156840f1a7c32f42058d3e1d9a04fc1c5013d05f6192817c83e3104c0bc40cd882e0332063c065018d00e601c848e83df01a46f841d1882a1dc20e7c42303dd018e0318522837b071c3be418b83920812027c04f0d6905f6224862b04e235d20bcc56718bd05962b08169082e076a0a9c26d1be5051e203831d08ad04fe2b18c44816f159c05b412b83f2063c09b411d8af606140fb411986421eca086c44103a1039624e855f0a79038e1fa83e5049a0b62066c56903b902ee2b581ea816f02cc0ee409d8d0a38ca04dc44b040d024e1be82f0811f0e3c1eb838c811701643e5407b80d2334203cc5f900eb17a4316407384120854472405785120dca01dc38304d5002626086108007000c2488003092e1264004803b17ce2fec02b84d907262b2202bc06701390026006803d001100ee01d8097000a071c0e6805705aa037201dc03b00af023c004403b812e015c0e381cd01be129c06e82b300e616dc01d852080e7196c5e5403b8076125202bcb4d171600ec02b4003800629c4001865914c1017e00d8dc280af00140e381cd01be037425382b305aa162c5a64053844e086c48e4043841e2482001c04300062e5c0298bcf0062015c5ba807317ce017c04d85e500b2021403d88f30dcd017e001805716ea01640218b9700a62f3c018807d000a017c03a808516ba1ba42e482d504ba360c14c836506ce2ba42478c1680e7000c02b8b7500b2010c5cb8053179e00c400281c7039a01e4006807300be01d4564808516ba1ba437382d51b0618cc0728e1d094e1f6a03cc46f0006010c0e581cd00f22d7411e8047004d01e602b807d048a0a5202bc00300862e5c0298bcf0392024c237810d00f201140238ae916ba170c05b815301162edc02b82e9161902de087811b1af22b22045c00300862e5c0298bcf012611bc086804716ba170c022808b15d1024e029807d000a071c0e68be701262d7416a804701ca131c24d409380b6014c5e78075008a2ba4049809b825a2cf2049c5c300b6022e018808502a61ba45db8d83091e1a5460b407580a62f3c2e18031000a071c0e6805f010a0adc37482b31b063664072405f821e04c40a38bfa80a700142e38049099611c2001c04300fa00140e381cd00ea11bc05b8053005200c4017802d021a05e404d80e5090e0b540014053816e01d4021800500be014c045809308de11f408680490e622f2a045c04300ea017c237808b021a012442a8b8a8117010c03a80b700be014c04584871806190c5c9408b97162da4066805917162afc08d8085171620f40714053800a05e405381bd038e0734006805300f201cc0728dcd02320b540878487169e02145258b69048e2afa02fc0b700ea010c00283fb038e0fc40e6805f017600340298073060e0464263808b028e039408782b305aa021415b8b4d049e038a08ccb93023a2dc205dc05f016e01d402180050176024e0498b7100b20462049c3fb07e2022c04983068233176c08c411d9c262b1208cc00507f60fc40458837060d02ee02f80b700ea11bc021807d01762d8c5c980590232011c14a4119800a131c0e581c7039a051c01380e5021e08f415982b7169902ee066883d01760154071811b0109038e37386330f9608ca066c0e90177190c05d405f816e01d4021805f019a043c03c8d791572046459240cd819a01e408d80e2819b01e4177848d1726046c562405f808601d4237810d008e011403c80b7000a017c56c8ad515ca190c2638af105de2aa402a82b70566185a02fc07508de0434021804700f202dc03e8005038e03343748d831b26073c08e82ef091a017c3c382b31c11047608e848d17250476321848d1805038e07180bb0c862ae2071c0e90176190c0498b92819b01e4042808900aa06b406682ef0176190c59240cd80aa123456240bb8aa2152c2a1854d1b42024c60140b78cb602ec25b8043008e2d340248b8b016e0034066804515b2054c5c38b25035a02243748d83091e1a545d240cd8392043c098811d1b962ae205dc043016e0334095807508de043407180ba825700140e381cd021e04c406e81651afa062a05dc0bb0109038e00286e91b06196c0c540bb80b202ea066c07508de0434021807d000a071c0e680e505aa0a5205bc043000a196c095409b969e2b7c2e482d504ba0d9414c4075808601f40028075013602dc0148031005e033427780e30996126a071c1c7039a039416a8b4f0b8e11c2066c07d000a071c0e6817901ca0b5409f8002816f01f400281c7039a033432d80e3021e037c0a380dd039e0acc16a8785016e000a071c65b019a0014071805b010a1ba46c1817d039f129c6d4817882fb016c04286e91b26360c00280a7038e073407282b305aa1e1c0be805f027f124c5a740e3800a071c0e68be3098e051c09f80e515860acc16a805516a202143978786819b00142fc800d008a07c407184a7019a073c6c18da90cb605e20f8c047008a012400680a70aa2152c2a1854d0566032c0e78d831b261e1c3ec8b4f02fa04b458f41cf839e072c0e486e9010a021c08d8d79032e2aa40d18aac839f07340e4805b00b201545b68ac3060a040a071c047008a012405381c70392038c08781cf0dd2021402d805900ae2f1c5708b5116da2c1c2db815305d22eba0e7c0051b26073c56f8b4f0b72))) (q (ReplayFast.packedGroup 6 0x1a8c4578a05086201c430e830501de15f427d84790e421c9438a86e109d2127450b8d4d12ea105c6ad8aaf02c21cc42a14071821e01a402887f90d060534153830b00e2372c6b4414d8b96039a028c3cd00a1037e218851f08f101461bc8273115e01a415380d9021e1fe46ba83070c3a03a40a6899b192a1a8c257806f0afa13ec1058a05086211e439087250e2a1b84274849d142e35344ba80df019a150c0538050829b01a415387f9060e35d41bc8273115622bc20f81c9020203fc34186a30a86186c12d84d505b20b5c02285c50299147e39287030a3d1fe619280688d0709cc64a451f81de1a0a139c3cb04e5037e0068015083e096c16c82d70c1e037a257c2a7083e1a8c0828d791b96008416b825b0a8509ce28a806884170d0c1cf4069879a01a2100c7f90d590656101806f1aad035620f817501aa07920a6c41f06ea0dcc12c85c280d70fd416b406986f2053420f8069101e09cc22c89e3115622bc087806b1336147c0768aaf041501ae20f837908b222ac45781c9041501a6126829b083e1164502824d101e278c087806b128e01a44cd851f01da060c630880b032901a603482011bca12bc6b44069849a107c4058068901f0934149414d879a0532399c6bb13d9133635d8a12836b105c0da8d5a86c70d8c200414d86620de44f187331336133407688ab115e043c407820b029a2aba407c60b13c51cce26683310d3f325425a86870d4113361bc833113c63254266899b05d6182e3058a04899b0cc464a824d083e043c25a80e70b021a1471484cc85d70d0c34383a0839b181450b406980d2066a06cc379144a0f2c1754095821e08ec30d81cd00060144013860101b20252175c3790dea2892105c3430416107c3b886730efa16bc1758275074116ee3108a3a86f311341bc4543889216ea1c4c68709690de619183cd192a1a8c34f84490c360de411d86870a96143a1bcc2230892209c4078cdb06f21acc677830105fa06646378ccf19260e242a1469f8e660d0c222868719ee143c1d0854b0bd61a7a399c2230e66209e1d786c914211cce08784950df10de611183790d92324c5088183135519c63998670901f11242c0818b0336080a350c58108961a82406c95113d626ac1c78a1090170d140ac836e900f0ebc50847558b02039c25a82031aae187433c818101d21d523fec0e70ffa187407482f68fe718845ac46e3930e136c4d8413f816206fc37182c1048a0dbc19d876914661c4c09f46e38e921b8c09f8a328fd319e430e86b08b7718ac31485ba8fb719d412a837483bb039c30e8a3701e213ec2bb81350dfa1bfc3cb871509d214cc0ee453789f614da2a6c9cd0af6153229bc47901de1cba1c3cd5301da0e1c29b81f88fb32cb459586f28fa703bc08c47cd9c4e11e23e5c4fb02311f1e129836e8f5309141b8435f89f604d215ec9d106be0af40a346f9821e1be21afc9eb06be27423ccc7751aa611e23cac42d08f11e3e12283748f0f090c2e1478183020e8a3bec6a7055610023b8c41f04b619d41b843878382354c3a583870ed1136e2bf84da8b17181c14f82c281b7036c2c5476792b603b44b447398cf212d239ac44b01d21ff2398c25b0cea0dd2397cd6b0e491cb630086ac8e5726c417789688def1bdc4dd470d886607e230dc1cb068a3572305c0ed063610c427d857d0c46187c095872500fa1d4417c825f049a0a5a26ac1010c3507f60fe83f681af05d406b409f81e210bc14f8313082a1a6c0df856901621ecc17787130e321d2c3b487030e8e0bc417b833f068204cc16382c10bbe098431284d50c1600bc04f870c872703b421983928df71d1c38c46f9821212dc637409b81d2026a37bc2ef12e112a66ab80a309511bae0b98175004d1b764ca857d132a150c0fc43f78aca18341fb46db80420412368c42b085a262a35ac5f905b11a863d480710ff9165e2ca859686bf0a7c1af469f883e1a8c1a1844508020aac3184689896a1a1c24a454d937627342a68986855f0fd41f383fb055d1a0e27d81368cbf25340c6892c8c7b0fd41f383708c3703fc013415f8406057c0cd4615928228340c289948b970c143fe417782ee00e22e3c607138d15161a386730a89170e1a280268b77107c6ae8d6f068e16ba2d2c3cd07ad163630f843316b10e1e178838703e5162e2b581ec8b0715ac21081bd03d2062c007855182e6009a2a6c18d03ed0abe6b782af0801150e07789948a4710b421489948a430c5c18e89b08a2710ac289451f9b4a378c6b4451388522772271c4491b2113861a3840089b703b40fc44cd840634646ab44cb880235bc15585ae8983042463684b781e203bc4c544af8552041a254c2031aae01bc08344999aaa115a24ac5810896080c1bfcd5700de0dfa247c01d0335122e0c0838a88f303bc2be81f888eb12d403680e688e3160422586b8889f18ac2d743f7816a13d439c43f18d9227fa174c60d05d10f5e1c689fe872715ec0fc438f81da060c0f9438d8d9227d21b4c61d01cd0d7e07882f686a706342bd81f685f7095414d42ef8ad23112175c6830d1216ba174c0b5058d0af63a58774857710840f441ff882607fa007c00f0c350ade21e8706849f15bc6b14073842201ca0cfc5b5033d04862088120848f0884647422f845e322211bc57b198108ce207844e844f00ac15e420b883e) (q (ReplayFast.packedGroup 6 0x59c0da42f585f20f6417a444f85ba0a743794407821e12dc0848c7a83b7076c31a43539a56192c69443458ad20d120edc77908ad027e04f89f082df103c2b1816f03b50d1611982ef126509e6218835284e702c417786a904e508060c6857b07161b3c0fb418b853e1054177842f0d3609e204fc03d13fe224c44a896d13ae027c4db41478d76280209ac569082e080406641159336251c0c18a0481ff266c34f8a0480af015c1bb40e18c52113a06bc437022900f61e6803c80a32d4c223855108bd00f601e8407088e035c3a48a250d8628ec028880f1421014620380d700a227443a48a25063a00f43618a3b16a603a42c0818b09f6254446388c3021e10a41d7814719ce1dec2838703001e0b1409a40d78d92101c0e4803d088e1dcc35184c5084235bc3fc810f00a21d242c08b5301fe062c457834501ae003c30380b50a42185c0708c54898b1fe43a48773080e01440fe8b5301d21b2426245518602039a262c97509f635921a2c8af1156003c50b40d7915622bc1a280d709aa19a43954407898a202c51289ab085a01444e8831d080e15441d487988aa300f42a88441101e20823ccc79908ad20864058c948aa313144058a2512a226ac216805113a20c742038a11075e1542405c3c90e91131626283bf007a1314220880b101f09b4175480b992a00f4262844108320ef422e44c5879a13122a8c4570aa21dd2262c749098a1f1e3648a04898b1d2440387c708421fe4028874903fa066427087210ed61b244a381830d3e13ec1fb8607014e325c50b8c9b098a07aa3e3c7f90e921f1c40347a98f5225d2403c6c913351fe63a480510fe71b244df47c7886213843908d530e2a1dd4177892312ea0ebc0a347a981621a7a3c7c19919251dce64a8749807a10645ab41fd86460c844df41d1830e060c4d240d7868a090c4df88af09aa035c50b81fd03a11d0e0828ca28e5f1724309469f81de13ec39784e08aa3354c270c43108f10ac635284e0807b0f3401e40a381460ac206bc56b0842035a290c42102ea1f1a148cd530e9607cc178818104be0e7a0dec72302cb1b5c0dc400f8842071c2b581bd001e154415d409393a20c4c4f5403d8a4201440498165021e0ce42608389007a1a7c049852100a2059408783390982039c30e82908d3f1b2401e44c1821e130215ec44510410a462898951100e0af201ec52100a2024c0b2803d021e28944df83390c0e1d0c3a480e7096a179c19c89bf084215ac7148a250c0e10544f1829f0d362e6c695869f1a3e0e24502842f07060df46578c2702aa0914053829100f607b23a4c61719c11d0e0498051137e278c14f8165133603b4398472b884205d41ba804703c91b8e03b819a8a43024c64a41658a4205944f1420b9476082c51745bb853e1cc21c7c0ed071d024e01e8421186a00f42108deb0126169666e89aa8127334c028803d0842182c257809308b90e3e3f984da812703b46f58379053e0c4c21c838f0e4a1d4417b85bb1bd60de421c838f01da0a7c18981c1021e1a6c20a84cd0306024c6378c9300de378c6ca81e487c31c9c1f0453b814e35fa297c52f0d590e3e26d838f1425063e0c78132858f0b1c0aa87490a761dcc25d4165862e0c4c4df403d807a26040b282c18d9225d20eec25f074104fe38e8980807b00f4028810f037e04fc22684090a421694215874313a20b144a8829f05821d2c19c8b2719b61da41d7833b142207741f18c950dc61caa3a1c6c9027d169636489ea827f014409f87f8870f2cb43b442c188261c4c3a181d70f1e0b020eec41306e20dcc12281610b4904fe4058419007a014418d813f06860dc41b9824502c220dc4e882c50826203a09fc05110160c6c20c803d1072104c058829f070e0ba4508842f027e1a7451d831b03b904fe0588413037e04fc0b081d70e261c643b4874706761ea41604387853e02c4209831b106e26ac50880ed08660e1c1af483980a2202c20c89d1106f30d438e480f853e16962d281d68f1f05843c7480b883230d425747f9944a278c17489be8feb15dc3cb87a50da713a429cc5390a5100f60b2803d008b25d43648980807b05943348051021e1b4c19c851f0636336c3718c6d0fea02c46278df5008a00f46428c3d0362088a3fac9bf0d922742371c0e901da2d4c4cd86c913551b4e64a8165883237ac0b242e981620a7c18d86d2841710540e887f505d1059620c8c35041601441bc816506261c7416289ab147603b408a8d5306bd0596028893313a225944e986e30e421c540b289ca84171064028820b08b91cc6311858c86bf1bf41af472b85d6097c17846d58daa021a38ec60b06361c7435d89828e3b0a7c05886d385de1a0e38c87470f41182e4e885cb8d76274a2d2c6fb0581024e39087250de61d44049420b8872082a28fc9eb12d226c43958569082e181c100c71d040112be39989ea86f310cc21a89ac858b2744058898084f306fc369420b93d627744c5820b0e5509ce38c87470589082e21887cc81b3158c06c414d8ac6102406cc16903b502562d085a70c5901c605981d880d3353450b405180a201a421d8449192901a61e6837900a201a421f89e30896266c222860a80d332541e586f480a30d3c13985a50ff201441bc8273115622bc03486830d4601c413c809480e309cc1bc80d900d20144341814d1336) (ReplayFast.packedGroup 6 0x230c0738629096a0c944638b53013a0c141288693052504de3648263008a039c25a82a3012600f44fa8975115e22ac3148581064a112404e825116a6080c182818105260a541d4807d036a088a022c2a3008a0a8c01e8137071a27d209bc2a303b604dc1e1828508060c8c36882f50d920eac24c880c850b0a1436483c393c628944a3899b0ad208cc3898d53072628821afc3230636278a162c10f0929076e131810f06be12520ebc3ab03b504de1518045058a075c09b83230981075e16281d7071b00f41f841d785460e340eb89ea871b0b141af82a3062e144c20482f507861ddc38a816f0d9228ca17ac7c714210b1615182c5144a15a44f1899b007a27d451083930e421c541198946858b0a8c13187350712039c30e8a250d36278c502842f007a27d419e840f037e0c6c261829d05890a8627d850718e507ce00f8019020504de151804505460f5c187803d026e07cc4ff8a251422103c36883ab08ae1dd46a982f483e70a8c01e838d026e0a8c1eb86c913c6266c0768569022b266c5028431022a088c0f98e27046504de15183d7026e0a1601e83c7050a1be209bc2a3007a0e341eb86c90546278c4cd80ed115a22a42b4841704c60dec18783c719ee288430e83930e421c9437c87150fde1c0c3a8858d1ab608cc150813687af0a8c02282a3007a0f5c131835f0546103c225830f07b227ac5128a1108560eac22b87750e961d643aa43d9881e06fc225830f007a1a6c0eb87c7085e0cf4162829d0de61d343fe43c38756115a162c4b50d02112c35181c90b021004162834c871f0eb41c54387883612121afc38904c50d4620d8331077508d6217823485b335bc20082d905d2199412885ae868b0c8c4cd42f9864627d217ac9ab04f228da179c32504da11046ba426384c63252177c5a30b5218b2174c5ab004a0d32162c15d0405098e13182b501250a8e6ec8092826b0c6c09a426388c6098c04982c5144e28ec4c189ed135a0de418d87cd066200f4500869b079e106c4f68379135a11e439082a3080d0b160498dd918e10a8e3f7840f0ad2356c151835d0e590a1614289fe858308f411f8292854706fc2088715019a356c0538351089d0a164a883b11449098e1318c9484e7127427a84e884c7024c198843d0836117a0b1c46702c509861e383a0840f00f434f898e831703bc4cd417981ce0c045a9416d88761f7a09ac433071d035e39a82f6815b1e7437d8178812702b44e8809313560b1419080d7144a10b429b40d7815a2744190809313560b1406b816d058a27444d5813502a627aa06bca3b13a20c8409a89eb01ae05b634f8a1082c701943eb80c681af10dc2bf832b087609b41e180d70e4e1ffc22d83e507ce0e843f48308826b0c84076835f1aa60e4c51b40ad815a2594049895b064204d40b1897102da1b243d4416d812602b42a8813482c70b0435d898302a709b419583c30315035e1e1832b086e15fc06b81f701d206040a9810c826b2594190895b12d21d9c2dd40ad826a1fcc2a88093026a05b44d8831b130e03b401e89b713760cf4218887910ee105c2b481bf0d36188c2a689cd0e421c9439387150fde1bcc3a880cd1ab60a8415182f5015a058c13182610db2081c336866b0b25081e35686030b2619ec285820682db1b2409a89bf02da26fc195826d0786172c0c5c4390d0e1f220b6c1351362024c4c3860b063610cc076843906f621e443b803d136e105c34386230a1e27342b6839309f61c84392873102561c543a886e1054203346ad82f509d602b400381630fae1ada09ac093026a113417787131aa61e544034135812605b409a899b03fa1ea4502413583160cac17787190e8e1c4c6a980b1079e04d427086dd06420f643d0413585de1c643b680b1007a263c3038321026a13ec1fb8d2b18b6349c263899e83170bbc3898d530ca20ba44f38279131504d6058813482db024c0b6818a82a70fd40a9416d85de1c643a387131aa602c4139899b03fa05b2139c3c3088a15a4343827304da0cac3e44273896e1f2a0c5c71d095e32541e1852082cb059438b409f875a0ec450240938126027c0c541d78d92278a0c5c03d084a325409fc1c90d46112c2c08b5301ce080c0ca819b02ba1004051c3030145027e1c48c948127027c4c082c5012628441e7813f0a4227aa09fc03d085e274414f89ff067a103c0df8951075a059c0eb83870e25024e4c082c5079e274429089eb01260a7c1c48a3b007a27fc20781bf087a188409f871303ae059c4a8413f886a1a743fd874b0ed20bcc19d825f05f20e8204fc09f07120f3c290818b027e25a20c5c09f03160bbc38c874701620e242578313053e1e820c5c3890b95027e2a8809f137626c4217803d136e0cf44b28933068a0eb438987590b9612d433c82851399027e2a8803d013e10542a883cf0d3610f4328833d08c20c3c0c58969027e0a7c217860701ce2d4c30e80e905ee1d343a287ef0de61f642c5853506b61ab20c5c33d01620bbc0c587130e32147c25787590e8e160425a87a104e6080c33c83d9091519464ee89710dee0c4c14f80b10d0504d6303832104e604d22a8c32b1bad1486195846084e70d6c139416d8f420f6423c413782da058c2b4841106ba1ab431d865107720bd409b876500b2199a262c68719ee0c141d042f98cf228dc2bc86b0836b))))) (q (q (q (ReplayFast.packedGroup 6 0x8061098200812710c404942a1883a37aa139c41b056d091e2078246845f0fec001860107d20b7210dc0650701085e0378c78842301bc17041b5882606d2103c5730aea15bc4d44201885a04720fec0ed0e1907ee2f885ae83d319d412d85d083a70fb41f1837083a310646e241cd8ab6157447341b5882e27020d4c55b0aae2872039ccd500e6335446a822111bd01ce039820f11a501262108175009207920c5c4210f0e0dcc1b8823d0dd505f60be8809062220120bec31d062e21a20adc55b0aba15644bd413f883e132a09dc55b0aba155c4be410d8e2a07c2029ccc3057e33aa021c0530086014c494822112ad014e11680528087085402141038e3e07da07fc22f02fe238c11088d881bf10840e380db9ade170c20040bb81a202ea05ccdcf0172085411688e88173235410d88d8815b15bc2924015802a123a049c57b031a07ea036c0b90c1202b2034c43f08361c1a022c10303a5001e036813f000e373c01e40078126001c09f835f089201140fe806d068a037c06d850f0d6615b430e8323140a062c5108431031a07ec39286e104e601a206dc6a306be11240e381fd08460a9c20082e905f205f4087830f050a0d1433282c702b636d406d84e309f6141c31480e105b2171407f821701de074207fc18b144a286c3378c8081bf001c187806d008a024c087844501aa0d7c0da81fc81ab107424f40a981aa185202fc43f0755005e0f9805f0b5d001e0498045015202bc0368dcf01fe024c0038045015202bc00b80df003b0f1c13681a90219005e07f80930892001c3598305008a02a4057806d01be0f1c26283a5069201bc0cb40078126011405480af00da373c01e80930d0e19e407f844905c6011405480af00da071c351810f05ea0c84003820708460a9c36484011336062c17982c7031a007400b810518c5037e03680df05e903fe0368093008a02a40578dcf015201b426040df8332035464840af883a0eea054c13f03d20734049844901521acc180813b027e01b417a820705ae01b40cc80d518c102a60e6832505c604ec09f806d0cf2001e01e82f5040e03fc19086c9115222b44df899b13ea02a405784310af6063413c833d01be1c8c10080070eb61b7c1d683910f6e1b542f2850d0a59073609f81cd03d301b46e741cd827e043c19c806d008a043c08484b703a104ee0498687078e04ec61c8cf7008a01b40ce844505fa0bac130815d07ca065c0f4800d02f504ee087806d012633dc09d8687033a0f1c09f8045067212dc211821103d63534169834b09f6141c63f8455039a2892108c045027e043c19c806d012612dc67b813b03a3043c6a682a0827f01140498137883a10fc09b40d583a2197a036c093089616041018b53008a08440e980e7096a071c351813f06be07f43148303084635346b7840105e6057406a80e300da16643084293879a1f6a09fc09308961a8c022858105ee080c0ca81c7021e066c0ae813f0846100415384a8827f024c17b80450422074c25a80e716a605c409f842105960b14314869305250b16162809285270a4c39783528597027c11142118126112c2c080450d4608440ca820305960d361c4819a8597108c0e3815d02b20b2c0f2432194421b2451b42118422024c087832085e70e64179409f813e209c4fa41d78852075a108c093008a10746f583c9020712d420e8deb089616041018395032a2d4c07381c70d460bcc20080a3059633440f24045808a08441a8809280bf017c010810285af1b240c54207807a27fc16b8a2481ff0bd407f82070d920b5a1a5c10f096e141c27d8c7c80db1354036432182f20ce217bc38901250bce0ae82c78cca0d3210ec3a3030207ea100c43104010846108804582fe0112108c21119aa0112108c04506960d54049843f0b02080c0c08b5301d20eac1c6821105e605e46eb42118642105434d80e70c3a12d433c829f07120b1c19e842f09860bdc0df874f12461d6c1c74093992a0de40498953042226b413183790126260c10e895286f3325404983790d76254410889aa87570f24614438d927608744b6437984c6024c35d834a86ab24cc10e89648697254410e898085e725a410e8936858f25c410e89408547108c06d412b81da04aa105c43509b507e62f6866283a710740e9415588221ab20a3c10b0be5024e02282a30126325209ac7450de60d541614093879e1bd4022841d02da16943058093147627ac14f81348127011420e816d0c160c842d2803d0d361ccc0a38415053e0de4076815501261aec0fc8757041628bc32284cd0d5602d419e82c682ab011420e816d0e660de4305829f082a00f40a3869b064216940e086070eae133419e853b02a907e6303829f082a1a6c0e084c305ee1d343a987450fde1c9c2c581f906aa14ba0eec7210e4a1bcc3a8833b03ba0bc2151cc9504c7107421e8137879e117208ac093145a18244e840938c0a171a022c0450126098c1518137022a00f44ff810f022a28940da832305af101429189ab05ea11e41d58498850b007c00c8742836b0c9422482a704da04341798687078e09841d2824300de1b6c14241158d9225d42b4803d13ea062c45588af0892043c0da86b3022a0a161928449054e09b408683c704c20e941f2834b00de03846e581db84a20b5a0dac569007a27d43438114826f01140498263026e) (ReplayFast.packedGroup 6 0xdb430c8ad716f606c4015808701122a2c02a810f1bc22ada0c4c5cd0b6e1a9c2a786a507fe15242a0823d031211bc2d781f90ba617d43ea83a702460db433b41898d1e2fe2091cb8515ea01640d88ddc818f1a9c2a783ff0a9215045f08bc908de07e203ac1b31665015e02b84930cae2dca02bc0c700ea0d140208299007600a409185e70d1e0d142e983eb07f2062402b804f059e0b34199821b185637fc579421b89ca086c3f287cf0faa085c1d38aab14fe06c4113421b8c7230920c4c3450ba605642498189180a302427285b5158e01bc10d418983121f3c3f284d71855062631986b709b20dec26b819b00de2b42091c075018e11f41a28041053200ec2f981230926195c606412380b61a8c1ab85b30b6a0a2c0858c25064a013c498834f15de06c43d840c78082124c32b8a6e80eb0d14020829900ea29b4041c5e9051a29e203ac03b00820a641a2828b00ea2dbc5f680590b6618e45f885e706ae2fe203ac3450b9e11b4353854f07fe15242a0823d03f217a403a8c2f0c72002a03ac3450bd201d46108b7f0b6601641ab40758c7219042438c008077010414c8bb90516192c5de402980821a941f986a307f20e7c0148a6516ce2ee458285db00762f0c03a8bad0fe2020c1a48bb08107176c02c87cf0faa18cc6d883a70d6e120c0c38ddc80eb0d142f38bbf0a9208f423685410d4e153c1ff85cf03f22ec426b8493176900ee020802914ca2d9c02c8b051772381c39f8633074e1f3c01d819f178224c456e802d1b1500ee140802917720b3c5de8679018e01d431c8bbe805700ac2d9876e80530a0401d818900522ddc58780591b8e06ac39f83a7010637745e8408396ee371c39f83a70356020c027834f0f61020e1668227153900a6140803b00520a2c041863916f5020e145818900b2371c39f83a70c722c4c0d587b1069e020c6ee8bd481070a2c02782cd154200ac0418123168500a601d82810312175c145802916f62be45bf85b30bea1f3c6d8806300ea2dba014c28b0bae01642f186330f9e00a47068b1285171a9c145402980b2178c31987cf0e7e0e9c2eb81ab0f620d3c1ab8087044e38342d8802904ba0b3c1668aa080eb1a9c3518074831301045398a5f14b606241468a790bd21324536428d8d4e18e453b828b859e1cba0c4ce070c661f3c02086a70d4a1a8c11e834514d21eec536846f0b5e172453b86390c5a29e201dc28107f20fcc1cf80410d4a1a8c0c4803b069229ea01dc6a50d4600ec1a48b848077016401d85d30bda0a3460e403b80b211bc35386a50d4608f42d785b105161a3401d8b1c85171a94351868d183906261fc83f3073e0104145834503120d541a58a7314be1f9c534434b86aa0d4c1a543558d4a1a8c3468b1c86a706ac1a987890bc22fa21a9c6a50d461cfc1d3808700621a345f0434b96ee2be45b78b6b03560bb62db82ec851701040c485d305162ddc52f8af916de2e142f38b7f06960e9c3ea87e50d1e2e021a5c1ab010e00c45b584d705cf124c5b9428b8ba601040c482810516179c60e8a7b051b2c742f081ab0e7e18cc1d387cf044e021c3f28aa7005a30c4166893115e90a2e020818905020fe41f9839f05160e0c146428b8ba61e2c31987cf0e7a1f8c2ca86a7051a0a2c17183250c26174c02082e714e6383453b42e78b2a174c0d587b705ce0eda145c5d30f161cf43f1804105160a32173c34f00520972146cb0f0c7e2c5a145c6a305161a8c146862314f206ac4a2428d8c4e29e40d585d48517277c35d89e08503010414c40c796ce2c145d884c91785010e02187b9018e084c1048974818f266c10f895a814318fc5d140618c863012020c0a1008212445f4404181420104319828d17720a045bb828b1732018458786a300ca179406386b70cc20174171837b05ce382c60a40618d4e1a8c0308cc7070619842e9826506470c8c60a43498bda1a32173c041051a0d2455e849105ce2ec21a4c0410c66178c569849117f20b9e04b821681430a04146828b008219643198b65171202845d583850d6e12445c840a18c662e242f08afd0c661a8c2488b91018e1adc171837b1c162e8c27284d715762e540a1821680830a2c14087cf00822e640508b64825319045ca40a18bb617d42db8497171901ee3208b910bd22e8a020c28d05160a041f983f90cb22ee45bb849117d2010433c84c9070a0e84587807b15d62ee41f583f308b22cfc22881af127d019e35386a5047a0d142d78bd10b9a00e460c404185020a2c146865909222fa4020823d183a0b9c03385e7068a2f441a4834a80cf0ff41f98309182a139426b8acb17fa019c0a1810701422a745dc83eb07e6116459f812908a223e21a5c6a70d4a1a8c34685af06f600945dc877f0ec61a3c60c845300720ed43778aea869319642e4865318210b9e60e828116ee1a9c35182e305ce30542f38636868b1a9c352823d08da173c2d7432385c618da190c64f0fca309218bc5d90bb62dba188c64317e10c1632d8c04860716dc2da8bdc85fb17ac14a417786ba05da17cc0f30b750bde351854285eb10fc28741bd830633ec1d681bc85d7107c6ae877d0c610ba60158e5885c300bc04242d99cbe14b216bc007122d0b4e0ec82cb8f36162208ec2331c4e0472163c4490d650b160798730856f0f0417540718ace01c20dac4090369)) (q (ReplayFast.packedGroup 6 0x360c1d38da9010a129c087812502362a3c6f08abc808f00ac2ec8699008e00c402b8a5105da06c402a40578b6e00c4025836d1c0600c42ec86990362290402ac7bb0fa21f3c6c18db100c236a4097855f0a12146c24e8577193d012e2e686a50ced011e0158bdd0b9a00a413e8b8d0d4a1a8c3278bd50c862f6404a8036806b1a9435185ef073a1a32015c5d9005209fc13e802b171a1f943ea83a7006a02240968b32806b01d45d6402b805209fc01585d900b609f401880611b52144472b87cf0faa36c41d3812f1bba02140d28035171204b45974035805209f40d98b2903660494521849d0aee157c34c871b0f1a193c25d402b8b6a35ea014c04100520a24015803516ca297c0238b6b00aa2dbc02586931709012e34a8b81033e1f443e78d831b6200e40318ad715f2012c6d3405580621a545c08693170a067c3e887d51b060e9c01c8ad700960d94246817b16e6056409880bf15f1011e01a802900560a245b2865b05cd00d601a804100520a245318659005500d601480470056015c181802b006a18cc3e78dfb00a9015e0158055006a18cc3e780290512015c0338e57174d019e01480350c661f3c02a8057005637ec2da865b09263022030c5b71c5501560158029051201541a2849300c2196c03d4061972a2f942f4806080ab00a401a873f074e1cec6c1802b051201540338b8d0cb62f32033c0590d4600c46d480850a022e545f286430c9e301403c8c0080ab00a401a873f074e1cec6c1805900560a24353848d17222f24174864f006236a454b8bed094e172416a8618806b00ac0148289006a19642ed8059171a16dc0238ba70bea1f443ea8d83074e00e46ee8adb00960d940bd815915fa069c59440478d4a0d9c2e68676806b00ac0148289068a011c01a85e9014100d602a834501160b8c5c88e57174e1a4401a40578b9e1a941b3867680ab0d142ed80590f160dec3e787d5074e01545d185e90bce2e445d58e0715fa015c55d84d900bb124c5ca405780de085c668810f16522b6c0d6808880ab124c094404780b200ac3308493060a00ac04582e31bd900d63518146805700a45bb8035161e0104539805905122e6435386a5047a00ec0158bd10062021437486e71b0618cc3308c15008e2fa423785e90b5e16c42e48db3182212c42468bfc808f13243498c1c80572e641a2802b17d213240238c1c806b00a41e383cd16ee01045398289173200d45e8803100ae015401d811e80ab11bc0208a7300b21a9c352823d0dd21b9c6c186330cc230542f485af00ce095c02a405794e62f440188b7717322fa42f280571596017408d873f074e047a02bc03100de00ec08f86e91b06334457580390d2a3062023c5e70c8e305201dc12d167d00d65cc84930cba2ff2015c3450bd230545cc84870c922ff2014c04107e60fe4014803b005600d414c8b77008e0e8402b8be9091211bc0238c1d070a1a9c2a786a50a821a8c11e8bd10106094416782cd064a16bc60884d3153a17a425c89db182a18845054083983a1a9404c8aeb0f26020c60c825304ae19da04cc1590dc5020e0d887930f6230641a78c4280af00ec0158b77006a00a40208299008e30746e3873f074e016402b8bd10062020a02bc02b006a00a401d804105322ddc023847d0d460d142f98057064a042a02bcc1d009e0d3c03b87b0808f015c0238bd1068a179c31d8c14808f1a3c023805785163042023cc190b7e015c1f98099008e2cfc1d581b308aa1aa44a440478c023064239854f0a820974025804715d62a74269835d0a2e12e44fc4099806201641668a9d097236cc3c286f10107021c03bc1b3167d015e2ca85cd04ae173c12a805680cb0dec346405797a2306402c86a70d4a1a8c346837b00ae1e2c13285df0645015e39d8d83007201566f38aea806b00ac0208a72805700ec01480410532015c0158a5f14d200d453680770082020c6c7403580821eec2db806506ae29ec23285db047228f40c086990d461f443e787d51b0618cc6d882690f16120c171837b06fa15dc7058a7909ca137426b862514b229bc3c1806f1c5a05145ad850b14ae026401a86d918b236cc2af80e50e82055c01c82048057015c0208299007600a40c086990056119c2ec805b00aa00c42db87bb1c061f443e787d50366360c3198db11c5636cc241855f0a1212742bb80c70e821b7c2948dc71645031e0e181c5148e08e436c40558bb22dac0918be1018e016c2ec86a30f9e1f5431983a704d21e2c171837b1c162f642728ac100de38b45498b330366089a015c05700820a6401d823d00562dac02c80550247371c31987cf0bb6031e706828b17a901565e486a50d462f8406385ed0b621fb4346402b807600a42db802b00aa048c6c187d10bea02f418b807f1709048e014803b005601542db8123074e1f542fa80bd0b222e040c4817715ad048e014803b0056015410d812304d62e0401c8ad684d716dc35286a300b209ac6ee837b03620d24571421b8b6e00a401d802b00aa05640c4805904d637741bd81b30dc62ce20c4c15900961a9c2a783ff0a92150411e8b6f170a11bc0fc825502f501562db83f307f219e42eb83a10bea1f443e78d830c66371c5b78b8100ee00e46688ad6805716dc01886a70d4a17340c485d70bea1f443e787d51b0618cc1d38db31b8e129c33b8253049a) (q (ReplayFast.packedGroup 6 0x43c002843908820f1c09a4005800a08fc1e382430d1e0e82002c3c70002043c00982410032090c11e801f18ae2d1c6768b49199a0374002811f02ae338c029840103c2321c1ac886d063a2232029c23f19b2110c22081f300a631da0abc01f00260f1c00c810f0002315c06e811f169200146768339047a33345a48b470b52166c12082430882100430981e11a0a321c1ac886d0c0e225a098c85901da21fa029c17d05ca2202002c1c70261000600080050b52166c11e8613078e014a0a8cc6b057e31d2000c3c7000104fe187828480030014087813f10d20004221885303e603b46374001827e08fc2d4859b04860e843098000827f08f40028cc3047e333c2d4859b06f60b8c09f873b1b2609243098cea827f099c2ed8ce8800b054400283a9047e090c0ab83a10872111409f886e82af00140a38157000321a42d485a3047e08f41bd868710fa18bc3108d031996335c68085bd0bb600042fa415787520cac1604147903e08fc43783b110da017409fc6c310f900161d4813f02a209040a38243047a00140ab8400800b2c7c15f800482af02c405a80a702ae056442686c71091056600980230ad61ed20abc845104a108420e888f076222920a8c5a90b36184a0a3c5a90b3608f45908613057e2d0a09fc10f0872110409ac339058104c621c841d1add04be19e838e825b13cc2cf412b84da33ca01bc30b006e0c1a094c69b0ac21c12093c6850c560b1a092c43b0656353a04ac3cf0129016609a815480031f443e78d930c6636b4000878a806300c402c84ac824714242b78526820715d408185888037006c0a8411f8036062a08dc01b027d045e00d878681b7006c06d40df8036037a070c01b01c1003e00d800e8227006c2c1410d80360bda083c01b055d027600d809c806f006c01b40ff80361b92072c01b0421036600d8dc881a3006c2d740278036009a064c05905c1031e1fa83e706dd02fe00d80c90f7902f63d187908143111423d409586560082033c43f0d65012e11080d88037019c00d804a80ab0154308408b817a36dc133408382c2029c0ec406d882601b2012c60903fd008620e8458803700842258581004a006c041408981fa2d4a03bc55d00ed021e1e38c38804300843638088804308c401086c710350086366808701de008436388b48043008400d810509ee021c0458025032e025406380a11046061405f40a18aea09e40c680a0818f20ac44f8183017d025621f8687078a0e8c1f28094817f15d40fa80a18e4a354c37087bf0b1214cc633863f09d102663cd8056812b169c2d0868719ee0f142c287e10749022e045881d0456200a045c219042a2002044c6cd1169021e3638866810b152c11d4083869a080a03dc10d0f8101de110807680f3157411287b280ef16243cd824680eb10cc08e4073886604aa037c29f01e61632033c007102a231c3648231115d018620c806080cb15ac06881ec80c715ac0f34061887a249a02ec445056d016e110816905a5015e112858880ab3534309404b8096231c35d88ca80971b0436388d0808f0ccc12682da80831c5c3d185188077016c0178116807336042c4403584561622016ccd500e6044c46d402b82fe03fc46d8909043e2392014c23902c500260148009005a2fa413e8b9100560c42016c23d005201042e485f104fa00b45cc8b9f0d4e1a8c31c862d174500b6014802d047a01042e4848d17fa193c600402d801200a413e823d005a1734020804717d100b6014827b0072180401a802d001200a413f827d17622fa45c883210262012a01cc035005a0024014827f04fa08f401d80390b9e01045d88b9117ea04c43f2804b8faa0e9c04481b3167100e601d8035005a00a413f827d0096172412b8255177a2f545cf8c25064204c43e887d51b060e9c01c812715de379c589404b80760024014827d047a0104023c65b1721010635386a508de07ea01dc00900521a9c352823d17d2304423785f10b9216ba01ac02904fa00d4004802904fa1a9c2a783ff0a92150411e803b0cb6175c5c88bab173e11bc2e481f880770024014827d0d4a2e645f48c110c9211bc2e48037182900d632a864d173100b6004802904fa010435386a5047a29cc5318a6d08de17c401685ae80130104004802914e609f453186a70d46190c1688a78805b17243278a7680130024014802d0d4e1a9423685cf1b82305426b849317f900b6014827d001209fc02d8bd1006200b437386ed1b621f8c0158c1509ca2b2c5cc8bb90d4a1a8c01a8b0f0356018c60e85ef00ca38d201acb9917720fac1f986a300ee116459f845107720dec0b88c150bba04bc01a8c1d0cfa252a016c02904fa2e6401d808480571a9c35182d0801300a413e86a70d4a1764015846d0b9e370401686a71c1a011c0258643180a0024610404b8d4e2e7c0048b94808f196c3208ba2805b011c014802b068a17bc13b827504e21a9c35285cf08da370413e802d1746135c02e402d8f9e36c43ea83a7005a1f541d3813109ae02240d98b44805b016c025802d00aa066c0ac849315cd015602a806309263032025c087010a06c40d5810f0236012c02ac4931615012e00a819b020e05645554047805200ac35386a50b9e11b46e0827f04fa2e243218bbe8057016c014827f04fa00ac0238b89175a2f040258253049a1eec01887d10faa) (ReplayFast.packedGroup 6 0x842b4869b037e11ac2338469117e026c430857b0e361cdc38287130dc21c8408f80cd04f2187c05388a1110e0af434383c519ee067428a85470c3a21e427381f109de22e42678de909a1047e01082091059026e45f80e7096a187433c80210ad21a6c0df846b08ce11a42bb8737023e1b840c0809b09d9047e01085690d3606fc235846708d20b62089c6bb118903e630e80f88043008446086c7117d041636486cd118903fe0b788ce81f3119c23484f709cd030607c80f5003102f62358467026501263e084f90b11008601088310d8e20b201ec0f9059100860248021007a06040c280e51c3203fa010c049007a030405e802101ca05dc07fc0ff0d7a22f207fc6c7119d03963638864818300f4024802108ce11ac2b785270f561b8406080e50d9622f2072c56f08ca119c459869b0ab605fc08f40c1845a216c45986bd116e0da40bd40bd804202f43668842817b20d405e80c110a21604233846b0ade149c3d7876107120bd442788410cf21a6c07283db025e018441f40c18d7a213a05ec55b109d0086233846b0ade149c3d787110e520704095821503ee0f7408f85550ab6213c10a81f70866109c0fa821501de22cc3ee816103720ea4010888b065e2062024c8bb007b119c07f81050d3a15e40be884b10c205a446285610092204c0c7803d0a7e044c11488ad087a080c0c0818b023d01260cb88b9118a158405e853f0a82012444a81210c1a1afc43c8273115901266f7846508d610840248dd5028e1e7c28c816106ee07941f683f50182065406f41478af211ac23387a5028e149c0c481a7031502f62b0846508d611a40e788790c1a048444a8421057607ac0b080a70a3202f425e4197918a15ac0c788130fd61afc456418f918a15842bc846508d6119c01e8113045222b43ee81610a321e7c0c58146807b11942358189007a051c44a879f02d614620b4c17d020a063c0cd85790d3a11942358197118a15840b4419b88ca119c5e2849114cd065e232846719e2124461f418f82fa04140c785611189063e2bc818f0312044e232846b08ce069c0d681130a4d063e2bc869d08ca11ac0a3811f0f3e068c28c418b8912125c5354169828e047c3cf816883131194233817f966a1224598417d8d8204120bdcb5301d2119c234856f09d905de030804482d3068428c410581fe04140b4816f8d8e23220b4c1510d8e21820a8c0e70c3a12d433c846b08ce11a42bb85250f561b8439a84ec820b233c43288c50aae11942358467096a19e405687a705fe14640b5889900c21b3445940ff88d611a40e0812b0af6061407f81050f5e1b7c394815103ee0f743a085570abe212c45688b90fd6001c4094151842a23120a3c46b08d21a742bc871a826b11ac23384690aee139c1ea852481cb11ac23380e4823f11ac233811e8267063413c8ce50a4d03960728cc4825715ec07f8ce5040104a60c381348083158c0b48041028d047e07287a70a4d044e3d382ff0a3104162bd81c108d611a409481048223070423584690a7a1ca40fb41058f4e03fe2358467030a149a072c46908d61c12070c6710495000600080fe817f000405f401b8002006a068c00101c1003e000800e813b0004089402780020272011c00101c9007e00080d08033009c000c12b0002375a00bc421017500060008337025500060bb8001023e22c2000c177118605f40bb816f0b52168c2cd85ad087e000420d83270266008c44481c7002e218c08880ed02f500060bb816f1186140c18785a90b36006400f861310f605fc43182190002228c2188105047a14dc077815082ff07240998b53083a03a403c884c82fb1b04466417b955e2ac46b7417782de05c6363800682df205c363881082c702dc62489c882bf1b1448d415984b2045a0abc7e51b3e346a008c39b072e1002006c011001a066a07fc1cb01fe08ba06ec4f901b9025621d8094829b0c5417c4147843e0532083c3ef020d04fe0ca815e826b10140eb40d588720352083c3fd020d04ce12082430d4610fc200413188921002095c12b11621b1c455412b8d92047e36688c28223044411282191065037618980f100f1022e1df812a8047072401140538d2612d2011c6a3089635ba009c575043207f2002c20f02dd000608785a90b3608fc0098019048608f400f837b00020f1c002866900460dc408f841901ba312c6268c510b82184c62a81470572313c19c8c5305c6176c0454023878e04d4011805300fa00044368131027e055c43f831302661bfc3a2886d10fe0a7c3d0889682af0f1c0118135048608fc1d082c1065622343618687113504fe11f824101d22d4c078887f05de0c32098c23f04860e7c0c08859026204fc077818f02ad04fe087813e82af07d42bd889082632164121887f02620a7c219831302660a4437e41358046014c03e80050cd20f1c000823d08721114221844103a6223444d8859026221fc436831d031e082a011c10f0026007c11e8001078e00140ab80dd004600640298135032e0a84160830f0886060403e823f04820ce40bc82ef061a03a409987010dae0564414866f105d05660db835d037504d608783c7000a08f411f8243073e37cc221813482af312c1ad8c50826b07cc09a80ef047a0f1c002810f047e090c6f981f3026a03c442b413598de0d6c6354053878e08f411f8296800b)))) (q (q (ReplayFast.packedGroup 6 0x2822060c0250182044c0b1c6c712f5044e07f856f016d03fe36389fa81cb059411940c18d8e28aa00ac6a3089616040118e19032a2d4c00a800d01be028c07340bf80be01c205ac187030a264a01ece19007a2d4c0c880bf031e0302010c47f0902008202ec68708e201742f583430392111435182ea80f713dc0814071804a070a036c0710e25009636680b500da00940d5806901ce0e242b7861d09ee1b1c503807b04562d4c09980e901fa008c4f289c1085e12740c540b789ee01da05ac06d0166088403d40b38d8e25da042c7f50f7d01ee012806d035612d433c80690ade0e242ac84fd0d8e162450387bf030e1e946b18a1c80e31e946b1406d804a098c012806d044208ac36086c703b2239c5a98389011209cc05b406d804a10f42ac807b096a19e427e86c706a201b42b785890f7e1f043d287150ed60e24072807111ce25cc4b380b5030e182410540718ab215bc2c487c50e061f0438a87bf0eb207c40f388f7137a353c0b180710166061c18783d107a60212072c3890ab202240308b5303ce02de07481e112d501b602289cf12fe022403689e8810b044c1c5407b804a03942b784f10d821b1c0ec807700c2280a012c025034a156409b8069032e15bc0c2821509fa1b1c2c481030f7e10c43d28a0719ee1874100824f143900b620e83b2804b06942ac802d004a01a42b78197010a13f4363858912ee01ec4e04085834a00b401280690d4615642ba818509fa1b1c0818977086610c403b89e5140e27dc04282bc80d31b1c511402d8d8e0792012c02d0c2e00942b7855900d206e436381b680d3009427881850ade10fc2ac858902061f041e8843308621c543638069016e07c40f388f713660cbc6a7406992ce25cc304868719ee002c30e8200805b03fc034802c81ff00942b78559070e017c07f81b90d8e2644123895c81ff15bc2ac818509e2040c2c4843308621b1c4b981eb010e277a012c43f040603fc363897f004a273a07fc0ff008a080c2ac8335070e353c1028e27039508162ba8cfb0409072e363820882cb059c0b241a58356069427f8231025906960d581a5083a04d40728185042a15640818433086e05b40e541a581ca081c09a8185042a06ac2ac84f10b12040c3e084370e2a07640f886c10d8e0692100c1c10ade156424e84f10b12040c3df83dd0f2e08020dbc1b71311082e29c84ba83cb088410a895c834b15644d78985030a13c410a810300ee10cc21b8431034a2852011c423019e38645a9800d00460792104c97f046627f2041c24d02f6020c1ba41a5940627bc0d289d4840b1b1c50742018402139a101c221042a2562100c51d0e35070e36081c283ff1b346ef41fd83fa270c36589d483fb1b1435e89c0820b0eb4082414f812e053a0fdc1210d9626120b7c6c102dd071636081c483f3108c15380cf03b507de07b80fb003107d604b829883e71b044c241eb8f7e1f046a9871519f608cc4f941e7846607c44dc41a5877a06920f0c97312ce13f42178571093a188c0c541d98d8e26120ebc91f044a235a0eac20f1249074e492822511b9074636081cb8d8e27ba0e2c17113a9070e3638a30837313c416541b783e2257201dc5b9007506c619b8d4e80130dac00441ab82d23252045c4410115069619381d080af157402b4075841201d208ec209023902760e3809c834715c42c4418986660efc1268cf304ea06220d0c6c713c9067e3638a188337287c35e8a1c832f1b1c4ce418f884205d40f2418b853e0c540ea41898c620aac35a405b8aba016a0afce2902bd031e12680c71ad1057e0af863082ff0b740ed861082fb16542ce417b849a18f46b4416f8d8e28520aac36102a902662ae8099009504ce366813282d31b3436086c71451057e15582dc82631a8c153813082371dc408d400980120d8a0a8c22b0432051e363892e8273237410a88ec826b1b0436389ae82671b1c485412d8d821b1c48d412b8d821b1c4aa411f823e1b2c0af41218d8225e208fc6c11219044e0d88138820b05ac0dc40dd8c4637e2010c0dd004103e67138c48804300842c940dd80421b6206ac5610cde0552066c33101a902be2b48232808b033436380f9019a1b1c057810501ba02b44a785030ae204944fe804500ee25fa06ec0af020a05dc1a880dd015902be05680070d8e02bc07c41118d8e03e63668a22815f02bc066c007015902be05680f9019a03fc07280ad02220cac0574111856a1b1c4bf89cf0aba140c3e941058d8228e207fc6c7134d03e610c822b1255033607286af0d8e0332072c6c10d8e28e206ec97f13d203744e740cd934e27a451c8351029a273a05ec57d017902b60568914817b188c079861f1b3604b2056c6c71225021e193803987960742010c08700421b0407f40218042021c01c820f01ca021c01c8587096a039c056861d0cf204d446040ad8d8e021a01cc0870d8203fc04386c71182041404386c7010e13dc05680cd0042021c2ae80390b1219e43df80f900cd02b605680cd0042021c2ae88a710b6044405e8589113a1efc67b80f98f2e03e2088c4f7010d02b60a888c080730084043855d08d6119c01c80ac819b15c4043c0870226232204dc4450d161ae2043c8c50136218406688ad085a008410685690d3606fc23584690afa1c1408887210c3e221c0c088bf031a22843438086819b) (q (ReplayFast.packedGroup 6 0x5e0168087002e04f436686c7044215744f2806f010a01d4503804f0231021e36680b2807b00f40974085830e0592031c56f010900f63ae875f0dc21eb4369402d807a1fac09e81ab005a005c03180870231018e70c838900c600346f3403d807a02d421f8162805b1b3405c802d032e04f404881488173022401681aa807f083c01f40b1827a088a00ec32d00390136065804c81470ca40fc4017869e005a012c4a70049022e045818881331704070405781ae086410788e6807f03e41c940198d46112430d841f0652034c00c822f0261006620f82a70652034c02b804d05ba076c01f801880f314c467a400f801e0d3c0858079024a04f4043c6cd00d31b1c0348091143901e608c805f0269016e343808a80af0ab407b84a3018a029201fc0fb0225003e007834f021602e422381c9054e107c158808702d21a8c2c080e7021a186c307825b054a07a425f82de8073028c02b400f869e042c0078039011205a2007c0b9069e042c0588101001e0d3c08580b101d2016c03c8179007d01e60ff81fd023e15c427c80c1036a01e404c831d033503060fd86c5024100fe1a7810b088e05a470c80e70c5218ac2a2803f003d016e1a7810b0162111c20c83cb08b60c04073857100b502e603080b4816302e41a7810b088e0eaa02dc10f01fa04b409581c5016213e402d40b5816a04f205ccb5302d100fe1e6829305f600fc6c4404d86520a9c20f804c802f005408580b900be005c09540b9827a005e00b82150172032402f82210d7a257a05cc01700be01c410a87eb0181005e11682150172005c01289988217042c095805f0245042e0918419090a005409180bb022e017c05a813502161fac08781850866157403d410b80be066409a812d01da061408581090c4631a20a5c3cd03e9048e08b80bb002a04f408c84330d9a04640c28123023105263638a1c827b1b346e94123835201ea08cc6cd032d045e08886c70d82017c51c410f8d8e07ca07ec6c70d8228d206ec14d12cd035e476822512b9030636380c0819324bc110895c818324bc11588ec810719a404140bb818202ea048c509030a155c10a8575038213dc2c481030f7e1f041ee8d530f4a1c1404882368183030402f81d081831b340d04017802e010a05dc6c713b1028e3cd8c4880930c5406e4015802a08c402440a18d8e24f200ac01501371b34037c6c713ed01b636086c71405012e2ae82250095012600a805d00920054366806d06a201ba024c01500920176363890280930054366806d01360174022809f009205c44dc40498aba15bc62487150091027e363896e813705dc47f806f82e227da036c015025a1b040b88a0280bb075c110822b11c1012e2818118802b01bc366809b002a107c70c8b5301ea112c2c081950392017400681170efa11d200ac05f1ba6017c00a8069016606d402787390ade02cc3638a07143a061c036804a81371a24037409189be048a037c06102d100f6038812a802b00f400a405989f2068a00ec26d08820f1c343801d1872098407b80fb02ba00640488298809f0e240d540318866163a008c1070611002e19b83330022002c0e481ab01ce12d4351844b0b0238641c4868505e62d4c07e80a3080210942b5818f0c610046199801113ea002c19689bf0356266c18789e3009e02ec1f283e3144215ec219803101e6062c3a98a050e4e1a1c1e3821c809f266c219829f144a181c0e089750ad2013c3a68030809f104434d87ef00b100c607980dc805f15ac0e7401187e206ac1878333065a004470c80e7096a0e240c0861d0cf2144c36489d113d6284414f86350eba1d4406b4011865a0ccc0d5800b061e1b244e889ab13d610b40088a11078e111415e868719ee15b430e806f01e6083406e89810ea602ec39383e504390046216818b146d002e19b81ab0192050419b80c1066604540cf832d0296051409e8e1900621a8413e82750e12002c23886a1032216040e486a3013618c42ff8011084a0524152855303c6013c01781af036630ca027cc4719d606b46464031818204542c0810f052e013c018809f032602845aa849a8063311c69b8c5d1a6a348469985b7096600c20a5c053019105160a28b52828305045a940c9866e0322017cc41199233fc682802f0bae055a064c333065a03240cf81a50296045406081b1013e311c67581a7033232d20d2c0c9022a067c0d281b18d0e33dc34b81498292165c33b40c9833e0a0c144828f078e045408780a9033232946508c3b197603242dc8e20834b02a40cc8cb90cae32ea0cfc3330c2d04f609e8b5281ff03fc6b14039865e00e20c7c4a1027d026e0a4809a831703cc311809302b71fdc6fc411387ea0d1c01b40ff8f5a1d4a072c3291ad9030611180070462236a05ac0b500e20094060817702b6044c0cc80e500be03fa072c0c102ee03940c1843f075a062c28384f7079e32ca0c5c0c102c70cdc6c3415b804a03043ab80b481cb1b1c4d040b5804a02d41108162816b009405a80c18d9a067a05fc37f1c3102d605f80b5018201140ad8071004a0e2407f8113075a061c0724085810a162205ac07100be0304022815b004a063c05a818b004a044c0c7c025018201142b7838709ee141c30b80ff00ee33f44bd860712c503960728162818301c421f81b10181062e0b180ff02cb0eb407241138d8e) (ReplayFast.packedGroup 6 0x9bc00080b8803f102c20a805c8023112406880108037191c65e400d8452084c025803f0013014c0048b530355002602981ab1c32006c029807d0aee0604074800d008a002402e8389096a023c33c842f009203fc042400980a606ac00d800901ce007c0be800d1c5100260048053003e01c42b2800d008a00d405380cf00b201f420b8389011e00f4217806d067a01d40c38167075a077c38987590e720e2a01ec41f08960ccc0e480e30efa003423a4035808e014c03a800900a601b419982db048a007c03885650c0a0e2404783ad006a008e3378084803f034c1998505029d006e364800980120036044805303550026029802d00121b0c01e40098b02112c3518053019600241c480e708ea17f42ff85f9003e35cc6ab819501ea019c064813f001a008c2b5801b01be02d4040806902d6322a00fc389096a19e4350808700f6019c0168129029601a2004c005079a030c01e80e71c3212d433f868500a601ec22585450282051401681c9052e095400f807f0bfe126c004808108e637bc03380650a12010404a40c380a61b0c01640bd883e0d1c3398370813700fc04d80bd0139029615480c3014a12940bf409f818a017418c809e819b00740654053819a017c0028052819b08c40d540cb805a0c6404e40c9805a025410f8066818b0c5418f804480a7014c23040c1804a012a003c32b066e001a05dc04b026e0092032c42100c902e620f840101b60564065806a816f1b2403d406b87ca01aa005c61f00890016002800a8153001405440b5800a0452059c0051209028600288fa813f00144d8409d800a27aa04dc00514590256002898081230014484408f800a2812043c005142102160028a1a81030014519407d800a288203dc005146d01e6002899a80ef00144754075800a251a039c005115101c60028a1680df0014480406d800a27d2034c00513fd019e002895080c7001447a4061800a274202ec005137d0166002897480af0014472404f800a236a025c005122d011600289e2807f00144d5403d800a28ea01cc005123100d600289f5144a2814208833d02a9005e00289090d92245a009c0130d92005a016c00514490096002802480530704208869b067a0f8404940258d76246200bc00505ad001e002800711f500560028006802700140038908801f108c0724005802605a43668017001e004c002809b032e00542c0809d0169005e009800500dd003e00b8219001e009200bc013002e04ca012c013000a026a009c013004a00a403081348053005c0098025025a0864007402580be004e012841b0026001403680b300a20052012c0290026001400b806d016600b40bb80250089004e002806d06a200a40028575005a004c05d84f90072025404f4013802e00140368045005a02840148575002603b418d8d53009e1efc30e806709f219e403c8034804b027c27c8024805b001436389b88053001400b805c800b00140b48005002e04b40958071045600a41e782a1026a15d401681c5054603340b081bd02dd00b60028017025a13e40028029079e0a8409a841d02da07442198017025a0c4c00987250ea203b414f82f104be013c20687210e8a15d4095822b00e601f414b82450c760b0a014c029000a005c27c812c80530014095810f002e012c02240258ade00e2002c005002e04cc012822b02790096366802d05c600140588017004a0114073861d096a19e41c4813309f21b1c50383ad0352061c2b78028805b1b340028017004a0114073861d096a19e41c481330d8e00b2012c0050d9a046403480b0800b00f4002838902ee005c022802504561b1c0e9403d86a200141c48177002e01142b780250a0605c401e804b12e6061c09d897d006a1c3c082403d8a06249401c8934804b005c36388e711ba02144834005800a05441a88025083a05b401e8199002e01140028171079e00fc4c68997028e262414f8187075a103457f8b03046a1c2c08289a2807f0f3c002803d0332005c01f8044809f004c076843302b500fe0b8801702120304077818518ca0eb44de814d13bd00f63ab8025800a005c012817100ad00961a88005002e0114012815302e202440b885030192012c01e8934804b005c02280050a0605c40128199007e24944ae8973030a0eb41e78c92807f03240258939007e24d2012c00502e2140c00b80450172012c0604005802e1b1c002804f1a9a243c01288dc809f001420d8017015a0eec1938017039a1b1c47688e711fa01d446e40058d8e005c09c8005083a05b40274005802e073436380ad11da239c27b89110ade0b2c002404f802e1b1c47688f7029a23f2025c56f00ed00f6077804a8053016403187bf0f8603ac3ac87a50dae023c294852b037614340408028805b15bc4f28949140e03c421784f9030e00f200bc231022208c40b4807b002e112401686c7010e0cbc0448d4f014225bc4c8804f030a157427b8103086200744f940878d9a01ec016806f810e04f40378221001d01ee00b801d002e022401680c50d8e013c2b780c9016e1574218807a816f02dc4a140c9828e02144cb40c5802e00b43638089012324944ae809112f903060a38935029a24e205cc389070e1b1c027896b01ba2572042c221010901ee0c6807a81671b1c4c840858aba0212027c1e503aa032200bc231002d00c619d87810061))) (q (ReplayFast.packedGroup 5 0x4c364807900020174303800b011e003c196807d031a000c31480110cb200740cc8cae803b00946bb4011812e0a6c39781991975000e00986c900320054003800100ba181c00186590cba191c00886171a8500462828d3e8007005400380190356003c16386810cf2002400986c900f2002c047807d031a000402e8607065a000c2be8127089210c400f80730d46007401281070c2600dc00885f701d2097c04987210e461d143f7875b0dbe0e441ef833b067a0cfc1a082c30f4210040368033084201642b480ab0d5a02642e08509004214b2012c5c9012e0a6a00ecd2f0c7e34b2007c01900261b24000805d008a027c00a8007001201e4005808f0862062c03e400b8032004c000801f0d92017400a8007001201e40e0869b0356111467b801d0d0e187404f804508660a7c07984c303ba00c2000c015000e00640d580130d92002c022800900f201f4000806d003a023c218800f00b215a408e8074801f006400a80070012004c36480790356002c022807d011e0634000806d0666033c051800f00ea00bc23b83ad0332329c3238cb68017006400986c9002a001c00481ab06660b8c00580cf00f2009c047802500da108c21980f300fa024c0148721053a1fbc16e860101aa0212013c42319ee1a1c0ce815f03da09d41d281ef0531009600a80070356033c0e383330d4609340638d6902f6011c05e806b02e605d41f785fb01b219d408d8027011a0bf4359400b80320054003800900261b2403c8433066606ac02c856900ea010c005802500da00ac047818303323242015c41f088a33dc343808a804b047403e400b8032005400380090086004c364807500b201e417183330ca60094390800a804b105c2b487150fde02bc356808300d9004e0128015000e002401f8019035600b405880b7030a004c196800100b601840438199063e00d2009c015000e0064058802d001200fc00680130032005400380cb016200b4006802b004900d61d78ca680570ccc04e8009007e026c16280d3053a35a2009c01300c1009600a800700d200640d5802d01620ec40068005001200fc66d80cd010e060c3c74019802a08c40034013829a0272003c0070025005e01580090085001e05d8013000e106c00c843d002e03042c08051017d005e00c83890181001e0258019000e0e24012400780ae018c2098019037e02cc01a806f067a005c025869b0d7600e45a980e701d2187425580071bad00d6009805f0181006602b804b004a15a400c804f00ee004c02f80ad023a01ba00cc077086610c42168437014202cc04881530071000602686a30892186c0fb82a706660c1c00c841f014a) (q (ReplayFast.packedGroup 3 0x664054800b0cb2006a005ccb10c7e32b2001c0010d2a000400a8007078e000c1e68009033202a465f80190162002c016800d1931002e00c86c9004601b2001c0030c96195c32c8015000e00041e683c7001200540038005001614142cb8477033202a4657400b833202a465540038c96195c32c8015000e006400083cd000a0f1c0d580090892049c3148199015232bc655800305660a9c0058ca9001e09fc1438c9d007630da007c2a70cb20054003801900020f340028657078e00240d580a9033232ac3258caf08920c1c0a182951922094402a8016801709ec72d83068007141430b4001802a001c00c81ab0012) (ReplayFast.packedGroup 0 0x15000e000400183cd0009000e00a8007003206ac0018cf70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22302 : (runProg 6 (evenMask 217) (s22302,get4 s22302 0) p22302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u100 (R u84 Z2674 84) 100) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R Z5646 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),Z6612,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2734⟩,⟨⟨Z152,Z4378,Z152,Z152⟩,⟨(R u84 Z1018 84),Z6034,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u39 Z1783 39),Z7149,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z343,(R Z4833 u112 112),Z343,Z343⟩,⟨Z1184,Z6250,Z1184,Z1184⟩,⟨(R u56 Z2046 56),(R (R Z7475 u80 80) u116 116),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3394⟩,⟨⟨Z512,(R (R Z5185 u112 112) u126 126),Z512,Z512⟩,⟨Z1367,Z6440,Z1367,Z1367⟩,(R u109 Z2424 109),Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4065 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z790,(R (R Z5738 u107 107) u112 112),Z790,Z790⟩,⟨(R u93 Z1532 93),Z6676,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u56 Z2796 56)⟩,⟨⟨(R u65 Z221 65),(R Z4495 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),Z6084,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),Z7315,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z363,(R Z4910 u76 76),Z363,Z363⟩,⟨(R u56 Z1217 56),(R Z6296 u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2206,Z7583,Z2206,Z2206⟩,Z3462⟩,⟨⟨Z566,(R Z5283 u126 126),Z566,Z566⟩,⟨Z1408,Z6478,Z1408,Z1408⟩,(R u113 Z2513 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5886,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z6788 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 Z2846 56)⟩,⟨⟨Z275,(R (R Z4687 u107 107) u126 126),Z275,Z275⟩,⟨Z1116,Z6132,Z1116,Z1116⟩,⟨Z1962,Z7390,Z1962,Z1962⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z385,(R (R Z4997 u76 76) u112 112),Z385,Z385⟩,⟨(R u29 Z1267 29),(R Z6330 u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2316 109),Z7810,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5462 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1443 124),Z6524,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2531 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4235 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z953,Z5982,Z953,Z953⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7053 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u113 Z2921 113)⟩,⟨⟨Z296,Z4755,Z296,Z296⟩,⟨Z1147,Z6198,Z1147,Z1147⟩,⟨(R u39 Z1994 39),(R Z7429 u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z3335⟩,⟨⟨Z459,Z5089,Z459,Z459⟩,⟨Z1329,Z6386,Z1329,Z1329⟩,(R u45 Z2335 45),Z3579⟩,⟨⟨Z714,Z5531,Z714,Z714⟩,⟨(R u29 Z1483 29),Z6564,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2589 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z778,(R Z5678 u126 126),Z778,Z778⟩,⟨(R u29 Z1503 29),Z6620,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u56 Z2750 56)⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4414 u126 126),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1026 84),Z6050,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7207,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z350 u103 103),(R Z4854 u112 112),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1196,Z6262,Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z7493,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3422⟩,⟨⟨Z525,(R Z5220 u126 126),Z525,Z525⟩,⟨Z1380,Z6452,Z1380,Z1380⟩,(R Z2457 u44 44),Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z4094 u76 76) u106 106),Z35,Z35⟩,⟨Z794,(R Z5752 u126 126),Z794,Z794⟩,⟨(R u29 Z1554 29),Z6683,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2828⟩,⟨⟨Z250,(R Z4533 u112 112),Z250,Z250⟩,⟨(R u93 Z1076 93),Z6102,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,Z7334,Z1925,Z1925⟩,(R u64 Z3169 64)⟩,⟨⟨Z367,(R Z4926 u76 76),Z367,Z367⟩,⟨Z1230,(R Z6304 u80 80),Z1230,Z1230⟩,⟨(R Z2212 u44 44),(R Z7637 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3467⟩,⟨⟨Z571,(R Z5302 u107 107),Z571,Z571⟩,⟨Z1413,Z6486,Z1413,Z1413⟩,(R u113 Z2517 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u20 20),Z5907,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1594 93),Z6876,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2850 56)⟩,⟨⟨Z284,(R Z4707 u112 112),Z284,Z284⟩,⟨Z1121,(R Z6146 u116 116),Z1121,Z1121⟩,⟨Z1968,(R Z7406 u80 80),Z1968,Z1968⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z395,(R (R Z5010 u76 76) u126 126),Z395,Z395⟩,⟨(R u93 Z1292 93),(R Z6340 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),Z7846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5479 u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1450 84),Z6536,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2555 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z5992,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2946⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨Z1158,(R Z6210 u116 116),Z1158,Z1158⟩,⟨(R u39 Z2001 39),(R (R Z7438 u80 80) u116 116),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3352⟩,⟨⟨Z472,(R Z5110 u112 112),Z472,Z472⟩,⟨Z1349,Z6410,Z1349,Z1349⟩,(R u45 Z2339 45),Z3589⟩,⟨⟨(R Z720 u80 80),(R (R Z5575 u107 107) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),(R Z6580 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2613 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,(R (R Z5700 u112 112) u126 126),Z782,Z782⟩,⟨(R u29 Z1507 29),(R Z6656 u116 116),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u84 Z179 84),(R Z4446 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1036 84),Z6062,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7295 u80 80),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z354,(R (R Z4887 u106 106) u126 126),Z354,Z354⟩,⟨Z1203,Z6274,Z1203,Z1203⟩,⟨Z2144,Z7531,Z2144,Z2144⟩,Z3439⟩,⟨⟨Z550,(R Z5245 u126 126),Z550,Z550⟩,⟨Z1386,Z6460,Z1386,Z1386⟩,(R u49 Z2496 49),Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4115 u76 76) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z798,(R Z5816 u126 126),Z798,Z798⟩,⟨(R u29 Z1565 29),Z6704,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z261,(R Z4546 u126 126),Z261,Z261⟩,⟨Z1091,(R Z6112 u80 80),Z1091,Z1091⟩,⟨Z1936,Z7339,Z1936,Z1936⟩,Z3237⟩,⟨⟨Z372,(R Z4957 u76 76),Z372,Z372⟩,⟨(R u84 Z1238 84),(R Z6309 u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2298 45),Z7680,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩,⟨⟨Z579,(R Z5426 u112 112),Z579,Z579⟩,⟨Z1425,Z6500,Z1425,Z1425⟩,Z2522,Z3733⟩⟩,⟨⟨⟨Z87,Z4187,Z87,Z87⟩,⟨(R u84 Z922 84),Z5942,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1623,(R Z6935 u80 80),Z1623,Z1623⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z288,(R Z4732 u126 126),Z288,Z288⟩,⟨Z1135,Z6156,Z1135,Z1135⟩,⟨Z1974,(R Z7413 u80 80),Z1974,Z1974⟩,Z3318⟩,⟨⟨Z406,(R (R (R Z5049 u76 76) u112 112) u126 126),Z406,Z406⟩,⟨Z1310,Z6366,Z1310,Z1310⟩,(R u109 Z2326 109),Z3540⟩,⟨⟨Z685,(R (R Z5501 u112 112) u126 126),Z685,Z685⟩,⟨(R u29 Z1468 29),(R Z6548 u116 116),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2574 u116 116),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4328,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z969 84),(R Z6006 u116 116),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7073 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u39 Z310 39),Z4800,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1169,Z6218,Z1169,Z1169⟩,⟨(R u39 Z2032 39),(R Z7444 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3359⟩,⟨⟨Z480,(R Z5133 u112 112),Z480,Z480⟩,⟨Z1355,Z6418,Z1355,Z1355⟩,(R u45 (R u39 Z2384 39) 45),Z3596⟩,⟨⟨Z732,(R Z5593 u112 112),Z732,Z732⟩,⟨(R u93 Z1491 93),Z6588,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2617 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4043 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z786,(R Z5723 u126 126),Z786,Z786⟩,⟨(R u93 Z1527 93),(R Z6664 u116 116),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2785 u126 126)⟩,⟨⟨Z194,(R Z4463 u126 126),Z194,Z194⟩,⟨(R (R u84 Z1040 84) u116 116),Z6070,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z7301 u80 80) u116 116),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3105⟩,⟨⟨Z358,(R Z4897 u112 112),Z358,Z358⟩,⟨(R u56 Z1210 56),Z6282,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2158 u44 44),Z7543,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3455⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z5259,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1402,(R Z6472 u116 116),Z1402,Z1402⟩,(R u113 Z2509 113),Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5862 u107 107) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z6770,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2841 56)⟩,⟨⟨Z267,(R Z4603 u112 112),Z267,Z267⟩,⟨Z1108,Z6122,Z1108,Z1108⟩,⟨Z1943,Z7372,Z1943,Z1943⟩,Z3263⟩,⟨⟨Z379,(R (R Z4977 u76 76) u126 126),Z379,Z379⟩,⟨(R Z1251 u120 120),(R Z6316 u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2306 45),Z7725,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3498⟩,⟨⟨(R Z588 u44 44),(R Z5441 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6512 u116 116),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u49 Z2526 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z5960,Z926,Z926⟩,⟨(R Z1653 u80 80),Z6951,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨Z292,(R Z4740 u76 76),Z292,Z292⟩,⟨Z1143,Z6186,Z1143,Z1143⟩,⟨(R u39 Z1984 39),(R Z7420 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R Z5067 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z6371,Z1321,Z1321⟩,(R u45 Z2331 45),Z3572⟩,⟨⟨Z693,(R Z5519 u126 126),Z693,Z693⟩,⟨(R u29 Z1474 29),Z6556,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2578 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4351 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,Z6016,Z979,Z979⟩,⟨(R u100 Z1751 100),Z7087,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2999⟩,⟨⟨Z331,Z4815,Z331,Z331⟩,⟨Z1173,Z6244,Z1173,Z1173⟩,⟨(R u39 Z2039 39),(R Z7457 u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3373⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5147,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1359,Z6430,Z1359,Z1359⟩,(R u45 Z2394 45),Z3616⟩,⟨⟨Z748,(R Z5618 u106 106),Z748,Z748⟩,⟨(R u93 Z1495 93),Z6596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2708 113),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z773 u80 80),(R Z5652 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z6614,Z1500,Z1500⟩,(R u56 Z2745 56)⟩,⟨⟨(R Z162 u20 20),Z4386,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1020 84),Z6038,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1789 u36 36),Z7165,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u124 Z3029 124)⟩,⟨⟨Z347,(R Z4836 u126 126),Z347,Z347⟩,⟨Z1190,Z6251,Z1190,Z1190⟩,⟨(R u56 Z2050 56),(R Z7479 u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3395⟩,⟨⟨Z518,(R Z5186 u112 112),Z518,Z518⟩,⟨Z1368,Z6442,Z1368,Z1368⟩,Z2444,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,(R (R Z5741 u107 107) u126 126),Z791,Z791⟩,⟨(R u93 Z1534 93),Z6678,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R u65 Z232 65),(R Z4506 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z6086,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z7323,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z364,(R (R Z4916 u76 76) u112 112),Z364,Z364⟩,⟨(R u56 Z1221 56),(R Z6300 u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2209,(R Z7599 u116 116),Z2209,Z2209⟩,Z3463⟩,⟨⟨Z567,(R (R Z5296 u106 106) u126 126),Z567,Z567⟩,⟨Z1409,Z6480,Z1409,Z1409⟩,(R u113 Z2514 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5894 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z6798,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u56 Z2847 56)⟩,⟨⟨Z276,(R (R Z4702 u112 112) u126 126),Z276,Z276⟩,⟨Z1117,Z6134,Z1117,Z1117⟩,⟨Z1963,(R Z7400 u80 80),Z1963,Z1963⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z386,(R (R Z5000 u76 76) u126 126),Z386,Z386⟩,⟨(R u93 Z1281 93),(R Z6332 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),(R Z7833 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3527⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5463,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),Z6528,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2532 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4246 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z954,Z5984,Z954,Z954⟩,⟨(R (R Z1658 u80 80) u128 128),Z7056,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2933 113)⟩,⟨⟨Z297,Z4757,Z297,Z297⟩,⟨Z1148,Z6200,Z1148,Z1148⟩,⟨(R u39 Z1995 39),(R Z7431 u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3337⟩,⟨⟨Z465,Z5093,Z465,Z465⟩,⟨Z1341,Z6402,Z1341,Z1341⟩,(R u45 Z2336 45),Z3581⟩,⟨⟨Z716,(R Z5537 u112 112),Z716,Z716⟩,⟨(R u93 Z1484 93),Z6570,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2590 49),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3996,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z779,Z5679,Z779,Z779⟩,⟨(R u29 Z1504 29),Z6622,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2752⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4415 u126 126),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1027 84),Z6052,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u100 Z1848 100),Z7233,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3038⟩,⟨⟨(R Z351 u103 103),(R Z4857 u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1198,Z6264,Z1198,Z1198⟩,⟨(R u45 Z2095 45),Z7504,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3432⟩,⟨⟨Z528,(R Z5230 u112 112),Z528,Z528⟩,⟨Z1383,Z6454,Z1383,Z1383⟩,(R u49 Z2490 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4100 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,(R (R Z5805 u107 107) u126 126),Z795,Z795⟩,⟨(R u29 Z1555 29),Z6692,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2831⟩,⟨⟨Z255,(R Z4534 u112 112),Z255,Z255⟩,⟨(R u93 Z1077 93),Z6104,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,Z7335,Z1928,Z1928⟩,(R u64 Z3170 64)⟩,⟨⟨Z369,(R (R Z4931 u76 76) u107 107),Z369,Z369⟩,⟨(R u84 Z1232 84),(R Z6305 u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2214 u44 44),Z7638,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3471⟩,⟨⟨Z573,(R (R Z5305 u112 112) u126 126),Z573,Z573⟩,⟨Z1414,Z6488,Z1414,Z1414⟩,(R u113 Z2518 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u20 20),Z5915,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1595 93),(R Z6932 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z285,(R Z4708 u112 112),Z285,Z285⟩,⟨Z1124,(R Z6148 u116 116),Z1124,Z1124⟩,⟨Z1969,(R Z7407 u80 80),Z1969,Z1969⟩,(R u64 Z3280 64)⟩,⟨⟨Z398,(R Z5011 u76 76),Z398,Z398⟩,⟨(R u93 Z1293 93),Z6350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2321 109),Z3536⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5489 u106 106) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z6538,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2556 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z5993,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7068 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2953⟩,⟨⟨(R u39 Z304 39),(R Z4779 u112 112),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1160,(R Z6212 u116 116),Z1160,Z1160⟩,⟨(R u39 Z2002 39),(R Z7439 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3353⟩,⟨⟨Z475,(R Z5113 u126 126),Z475,Z475⟩,⟨Z1350,Z6412,Z1350,Z1350⟩,(R u109 Z2364 109),Z3591⟩,⟨⟨(R Z721 u80 80),(R (R Z5579 u112 112) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),Z6582,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2614 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R Z5701 u112 112),Z783,Z783⟩,⟨(R u29 Z1508 29),(R Z6658 u116 116),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u100 Z180 100),(R Z4449 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u84 Z1037 84) u116 116),Z6064,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7296 u80 80),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z355,(R (R Z4889 u107 107) u112 112),Z355,Z355⟩,⟨Z1204,Z6276,Z1204,Z1204⟩,⟨Z2145,(R Z7540 u116 116),Z2145,Z2145⟩,Z3451⟩,⟨⟨Z555,Z5249,Z555,Z555⟩,⟨Z1394,Z6462,Z1394,Z1394⟩,(R u49 Z2505 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,(R (R (R Z5845 u106 106) u112 112) u126 126),Z799,Z799⟩,⟨(R u29 Z1567 29),Z6759,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z262,(R Z4547 u126 126),Z262,Z262⟩,⟨Z1095,Z6114,Z1095,Z1095⟩,⟨Z1937,Z7345,Z1937,Z1937⟩,(R Z3259 u128 128)⟩,⟨⟨Z374,(R (R Z4961 u76 76) u112 112),Z374,Z374⟩,⟨(R u84 Z1239 84),(R Z6312 u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2299 45),Z7692,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩,⟨⟨Z582,(R Z5429 u126 126),Z582,Z582⟩,⟨(R Z1434 u20 20),Z6502,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u49 Z2523 49),Z3735⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨(R u84 Z923 84),Z5947,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u64 Z1624 64),(R (R Z6940 u80 80) u116 116),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨Z289,(R Z4733 u76 76),Z289,Z289⟩,⟨Z1137,Z6164,Z1137,Z1137⟩,⟨Z1975,(R Z7414 u80 80),Z1975,Z1975⟩,Z3319⟩,⟨⟨(R u1 Z408 1),(R (R Z5050 u76 76) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,Z6368,Z1315,Z1315⟩,(R u109 Z2328 109),Z3542⟩,⟨⟨Z686,(R Z5502 u112 112),Z686,Z686⟩,⟨(R u29 Z1469 29),Z6550,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2575,Z3797⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4334,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z970 84),(R Z6008 u116 116),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,(R Z7074 u80 80),Z1712,Z1712⟩,(R u124 Z2976 124)⟩,⟨⟨(R u39 Z320 39),Z4804,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1170,Z6220,Z1170,Z1170⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7453 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3361⟩,⟨⟨Z491,(R Z5136 u126 126),Z491,Z491⟩,⟨Z1356,Z6420,Z1356,Z1356⟩,(R u45 Z2385 45),Z3613⟩,⟨⟨Z745,(R Z5596 u126 126),Z745,Z745⟩,⟨(R u93 Z1492 93),Z6590,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2626 u116 116),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4044 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,(R (R Z5733 u106 106) u112 112),Z787,Z787⟩,⟨(R u93 Z1528 93),(R Z6666 u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),Z4466,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z6078 u116 116),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7302 u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z359,(R Z4903 u126 126),Z359,Z359⟩,⟨(R u56 Z1211 56),Z6286,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2159 u44 44),Z7544,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3456⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5263 u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1403,Z6473,Z1403,Z1403⟩,(R u113 Z2510 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5868 u112 112) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z6774,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z268,(R (R Z4655 u106 106) u112 112),Z268,Z268⟩,⟨Z1111,Z6124,Z1111,Z1111⟩,⟨Z1948,(R Z7383 u116 116),Z1948,Z1948⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z380,(R (R Z4986 u76 76) u112 112),Z380,Z380⟩,⟨Z1254,(R Z6318 u80 80),Z1254,Z1254⟩,⟨(R u45 Z2310 45),Z7761,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3500⟩,⟨⟨(R Z590 u44 44),(R Z5449 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6514,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u49 Z2528 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z5968,Z927,Z927⟩,⟨(R Z1654 u128 128),Z6971,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u56 Z2859 56)⟩,⟨⟨Z293,(R (R Z4746 u76 76) u112 112),Z293,Z293⟩,⟨Z1144,Z6188,Z1144,Z1144⟩,⟨(R u39 Z1986 39),(R Z7423 u80 80),(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z3326⟩,⟨⟨(R u65 Z440 65),(R Z5068 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z6372,Z1322,Z1322⟩,(R u45 Z2332 45),Z3575⟩,⟨⟨Z694,Z5523,Z694,Z694⟩,⟨(R u29 Z1475 29),Z6558,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2579 49),Z3830⟩⟩,⟨⟨⟨Z139,(R Z4362 u126 126),Z139,Z139⟩,⟨Z988,Z6024,Z988,Z988⟩,⟨(R Z1763 u106 106),Z7107,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3015⟩,⟨⟨Z332,(R Z4821 u112 112),Z332,Z332⟩,⟨Z1180,Z6246,Z1180,Z1180⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z7459 u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,Z3375⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5163 u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1360,Z6432,Z1360,Z1360⟩,(R u45 Z2395 45),Z3617⟩,⟨⟨Z750,(R Z5623 u126 126),Z750,Z750⟩,⟨(R u93 Z1496 93),(R Z6606 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2714 113),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3990,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R Z5658 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z6616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u56 Z2748 56)⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4388,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1021 84),(R Z6042 u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7190 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z348 u103 103),(R Z4844 u112 112),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1193,Z6252,Z1193,Z1193⟩,⟨(R u100 Z2069 100),(R Z7480 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3410⟩,⟨⟨Z519,(R Z5192 u126 126),Z519,Z519⟩,⟨Z1369,Z6444,Z1369,Z1369⟩,Z2450,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4086 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,(R (R Z5745 u112 112) u126 126),Z792,Z792⟩,⟨(R Z1552 u126 126),Z6680,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u39 Z2803 39)⟩,⟨⟨Z244,Z4518,Z244,Z244⟩,⟨(R u29 Z1062 29),Z6094,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u109 Z1917 109),Z7327,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z365,(R (R Z4919 u76 76) u126 126),Z365,Z365⟩,⟨(R u84 Z1228 84),(R Z6302 u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2210 u44 44),Z7625,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3464⟩,⟨⟨Z568,(R (R Z5298 u107 107) u112 112),Z568,Z568⟩,⟨Z1410,Z6482,Z1410,Z1410⟩,(R u113 Z2515 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z5899,Z883,Z883⟩,⟨(R u93 Z1592 93),Z6809,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z277,(R (R Z4703 u112 112) u126 126),Z277,Z277⟩,⟨Z1118,Z6138,Z1118,Z1118⟩,⟨Z1964,(R Z7402 u80 80),Z1964,Z1964⟩,(R u64 Z3274 64)⟩,⟨⟨Z389,(R Z5001 u76 76),Z389,Z389⟩,⟨(R u93 Z1286 93),(R Z6336 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),(R Z7835 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3528⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5474 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1446 124),Z6533,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2553 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4247 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),Z5988,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7057,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2934 113)⟩,⟨⟨Z298,(R Z4763 u112 112),Z298,Z298⟩,⟨Z1154,Z6202,Z1154,Z1154⟩,⟨(R u39 Z1996 39),(R Z7435 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3339⟩,⟨⟨Z469,(R Z5097 u112 112),Z469,Z469⟩,⟨Z1347,Z6404,Z1347,Z1347⟩,(R u45 Z2337 45),Z3582⟩,⟨⟨(R Z718 u80 80),(R Z5540 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),Z6572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2591 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,(R (R Z5693 u107 107) u112 112),Z780,Z780⟩,⟨(R u29 Z1505 29),Z6624,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2754⟩,⟨⟨(R u84 Z173 84),Z4426,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1029 84),Z6054,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7243,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R Z3051 u107 107)⟩,⟨⟨(R Z352 u103 103),Z4858,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1200,(R Z6270 u116 116),Z1200,Z1200⟩,⟨(R u45 Z2096 45),Z7514,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3433⟩,⟨⟨Z531,(R Z5233 u126 126),Z531,Z531⟩,⟨Z1384,Z6456,Z1384,Z1384⟩,(R u49 Z2492 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,(R (R Z5809 u112 112) u126 126),Z796,Z796⟩,⟨(R u29 Z1556 29),Z6694,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z258,(R Z4535 u112 112),Z258,Z258⟩,⟨(R u93 Z1082 93),Z6106,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z7337 u116 116),Z1931,Z1931⟩,Z3183⟩,⟨⟨Z370,(R (R Z4932 u76 76) u112 112),Z370,Z370⟩,⟨(R u84 Z1233 84),(R Z6307 u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2215,(R Z7673 u116 116),Z2215,Z2215⟩,Z3488⟩,⟨⟨Z576,(R Z5306 u112 112),Z576,Z576⟩,⟨Z1416,Z6496,Z1416,Z1416⟩,(R u113 Z2519 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),Z5935,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,(R Z6933 u80 80),Z1606,Z1606⟩,(R u56 Z2852 56)⟩,⟨⟨Z286,(R Z4730 u126 126),Z286,Z286⟩,⟨Z1133,Z6150,Z1133,Z1133⟩,⟨Z1971,(R Z7408 u80 80),Z1971,Z1971⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5042 u76 76) u107 107) u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1304,Z6354,Z1304,Z1304⟩,(R u109 Z2324 109),Z3538⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5494 u107 107) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6540,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u113 Z2557 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),Z5996,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7070 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2964⟩,⟨⟨Z308,(R Z4782 u126 126),Z308,Z308⟩,⟨Z1165,Z6214,Z1165,Z1165⟩,⟨(R u39 Z2003 39),(R Z7441 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3355⟩,⟨⟨Z476,(R Z5122 u112 112),Z476,Z476⟩,⟨Z1353,Z6414,Z1353,Z1353⟩,Z2382,Z3594⟩,⟨⟨Z722,(R Z5580 u112 112),Z722,Z722⟩,⟨(R u93 Z1489 93),Z6584,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2615 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4032 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z784,(R Z5707 u126 126),Z784,Z784⟩,⟨(R u29 Z1509 29),(R Z6660 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4451 u112 112),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1038 84) u116 116),Z6066,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u100 Z1857 100),(R Z7298 u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z356,(R (R Z4892 u107 107) u126 126),Z356,Z356⟩,⟨(R u56 Z1205 56),Z6278,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2154,Z7541,Z2154,Z2154⟩,Z3452⟩,⟨⟨(R Z559 u76 76),(R Z5253 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1396,Z6464,Z1396,Z1396⟩,(R u113 Z2506 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4123,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z802,(R (R Z5852 u106 106) u126 126),Z802,Z802⟩,⟨(R u29 Z1568 29),Z6766,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z263,(R Z4548 u126 126),Z263,Z263⟩,⟨Z1101,Z6118,Z1101,Z1101⟩,⟨Z1939,Z7348,Z1939,Z1939⟩,(R Z3260 u128 128)⟩,⟨⟨Z377,(R (R Z4964 u76 76) u126 126),Z377,Z377⟩,⟨Z1241,(R Z6313 u80 80),Z1241,Z1241⟩,⟨(R u45 Z2301 45),Z7707,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495⟩,⟨⟨Z586,Z5434,Z586,Z586⟩,⟨(R (R Z1435 u20 20) u60 60),Z6504,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u49 Z2524 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z5954,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u64 Z1625 64),(R Z6941 u80 80),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u56 Z2856 56)⟩,⟨⟨Z290,(R Z4734 u76 76),Z290,Z290⟩,⟨Z1140,Z6178,Z1140,Z1140⟩,⟨(R u39 Z1980 39),(R Z7415 u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z3320⟩,⟨⟨(R u1 Z415 1),(R (R Z5056 u76 76) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1316,Z6369,Z1316,Z1316⟩,Z2329,Z3543⟩,⟨⟨Z688,(R Z5508 u126 126),Z688,Z688⟩,⟨(R u29 Z1470 29),Z6552,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2576 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4336,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z971 84),Z6010,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1735 u36 36),(R Z7077 u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u124 Z2987 124)⟩,⟨⟨Z328,(R Z4808 u112 112),Z328,Z328⟩,⟨Z1171,Z6228,Z1171,Z1171⟩,⟨(R u39 Z2034 39),(R (R Z7455 u80 80) u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3368⟩,⟨⟨Z502,(R Z5143 u112 112),Z502,Z502⟩,⟨Z1357,(R Z6426 u116 116),Z1357,Z1357⟩,(R u45 Z2386 45),Z3614⟩,⟨⟨Z746,(R Z5603 u112 112),Z746,Z746⟩,⟨(R u93 Z1493 93),Z6592,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,(R (R Z5736 u106 106) u126 126),Z788,Z788⟩,⟨(R u93 Z1529 93),(R Z6668 u116 116),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2787⟩,⟨⟨(R u1 Z206 1),Z4471,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R Z6080 u116 116),Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7308,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z360,(R Z4904 u76 76),Z360,Z360⟩,⟨Z1215,Z6288,Z1215,Z1215⟩,⟨Z2203,Z7559,Z2203,Z2203⟩,Z3458⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z5266 u126 126),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1406,Z6474,Z1406,Z1406⟩,(R u113 Z2511 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5874,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6781 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u56 Z2844 56)⟩,⟨⟨Z269,(R (R Z4667 u106 106) u126 126),Z269,Z269⟩,⟨Z1112,Z6128,Z1112,Z1112⟩,⟨Z1949,(R Z7384 u116 116),Z1949,Z1949⟩,(R u64 Z3267 64)⟩,⟨⟨Z382,(R (R Z4989 u76 76) u126 126),Z382,Z382⟩,⟨(R u29 Z1255 29),(R (R Z6326 u80 80) u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2312 45),Z7789,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3503⟩,⟨⟨Z618,(R Z5452 u126 126),Z618,Z618⟩,⟨Z1440,Z6516,Z1440,Z1440⟩,(R u49 Z2529 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,(R Z5970 u80 80),Z934,Z934⟩,⟨(R (R Z1655 u80 80) u128 128),Z6987,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨Z294,(R (R Z4749 u76 76) u126 126),Z294,Z294⟩,⟨Z1145,Z6192,Z1145,Z1145⟩,⟨(R u39 Z1989 39),(R Z7425 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),(R Z5071 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R Z6378 u116 116),Z1323,Z1323⟩,(R u45 Z2333 45),Z3577⟩,⟨⟨Z695,(R Z5527 u112 112),Z695,Z695⟩,⟨(R u29 Z1476 29),Z6560,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2587 49),Z3837⟩⟩,⟨⟨⟨Z141,Z4366,Z141,Z141⟩,⟨(R u84 Z1016 84),Z6030,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z7120,Z1765,Z1765⟩,Z3018⟩,⟨⟨Z334,(R Z4824 u126 126),Z334,Z334⟩,⟨Z1181,Z6248,Z1181,Z1181⟩,⟨(R u56 Z2044 56),(R Z7463 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3392⟩,⟨⟨(R Z510 u106 106),(R (R Z5176 u106 106) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1362,Z6434,Z1362,Z1362⟩,(R u45 (R u39 Z2397 39) 45),Z3620⟩,⟨⟨Z767,(R (R Z5641 u107 107) u126 126),Z767,Z767⟩,⟨(R u93 Z1497 93),(R Z6608 u116 116),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2719 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z776,(R Z5661 u126 126),Z776,Z776⟩,⟨(R u29 Z1502 29),Z6618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u56 Z2749 56)⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4403 u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1023 84),Z6046,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1845 100),(R Z7199 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z349 u103 103),(R Z4847 u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1195,Z6258,Z1195,Z1195⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z7481 u80 80),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3413⟩,⟨⟨Z522,(R Z5217 u112 112),Z522,Z522⟩,⟨Z1374,Z6450,Z1374,Z1374⟩,(R u64 Z2455 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z793,(R Z5746 u112 112),Z793,Z793⟩,⟨Z1553,Z6681,Z1553,Z1553⟩,(R u39 Z2807 39)⟩,⟨⟨Z247,(R Z4531 u107 107),Z247,Z247⟩,⟨(R u93 Z1070 93),Z6096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z7332,Z1924,Z1924⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z366,(R Z4923 u76 76),Z366,Z366⟩,⟨Z1229,(R Z6303 u80 80),Z1229,Z1229⟩,⟨(R Z2211 u44 44),Z7635,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3465⟩,⟨⟨Z570,(R (R Z5301 u107 107) u126 126),Z570,Z570⟩,⟨Z1411,Z6484,Z1411,Z1411⟩,(R u113 Z2516 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z5902,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),Z6834,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z282,(R (R Z4704 u112 112) u126 126),Z282,Z282⟩,⟨Z1119,Z6140,Z1119,Z1119⟩,⟨Z1966,(R Z7403 u80 80),Z1966,Z1966⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z391,(R (R Z5007 u76 76) u112 112),Z391,Z391⟩,⟨(R u93 Z1287 93),(R Z6338 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z7844,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5476 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6534,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2554 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4248 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z958 u20 20),Z5989,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7062 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2942⟩,⟨⟨Z299,(R Z4766 u126 126),Z299,Z299⟩,⟨Z1155,Z6204,Z1155,Z1155⟩,⟨(R u39 Z1998 39),(R Z7436 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3351⟩,⟨⟨Z471,(R Z5100 u126 126),Z471,Z471⟩,⟨Z1348,Z6408,Z1348,Z1348⟩,(R u45 Z2338 45),Z3585⟩,⟨⟨(R Z719 u80 80),(R (R Z5572 u107 107) u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6578 u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2612 113),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4016,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z781,(R (R Z5696 u107 107) u126 126),Z781,Z781⟩,⟨(R u29 Z1506 29),(R Z6654 u116 116),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2779⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4434,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1032 84),Z6060,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u100 Z1851 100),Z7285,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z353,(R Z4874 u126 126),Z353,Z353⟩,⟨Z1201,(R Z6272 u116 116),Z1201,Z1201⟩,⟨(R (R Z2133 u106 106) u107 107),Z7523,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3434⟩,⟨⟨Z533,(R Z5242 u112 112),Z533,Z533⟩,⟨Z1385,Z6458,Z1385,Z1385⟩,(R u49 Z2493 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4114 u76 76) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,(R Z5810 u112 112),Z797,Z797⟩,⟨(R u29 Z1564 29),Z6696,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2835 u120 120)⟩,⟨⟨Z259,(R Z4536 u112 112),Z259,Z259⟩,⟨(R u93 Z1083 93),(R Z6110 u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1935,Z7338,Z1935,Z1935⟩,Z3211⟩,⟨⟨Z371,(R (R Z4935 u76 76) u126 126),Z371,Z371⟩,⟨Z1235,(R Z6308 u80 80),Z1235,Z1235⟩,⟨(R u45 Z2297 45),Z7678,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨Z577,(R Z5312 u126 126),Z577,Z577⟩,⟨Z1419,Z6498,Z1419,Z1419⟩,(R u113 Z2521 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4183 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z5939,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1620,(R Z6934 u80 80),Z1620,Z1620⟩,(R u56 Z2853 56)⟩,⟨⟨Z287,(R Z4731 u126 126),Z287,Z287⟩,⟨Z1134,Z6154,Z1134,Z1134⟩,⟨Z1972,(R Z7412 u80 80),Z1972,Z1972⟩,Z3317⟩,⟨⟨(R Z405 u80 80),(R (R (R Z5045 u76 76) u107 107) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1307,Z6362,Z1307,Z1307⟩,(R u109 Z2325 109),Z3539⟩,⟨⟨Z682,(R (R Z5497 u107 107) u126 126),Z682,Z682⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6546 u116 116),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u113 Z2558 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z6000,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7071 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2965⟩,⟨⟨(R u39 Z309 39),Z4799,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1167,Z6216,Z1167,Z1167⟩,⟨Z2030,(R Z7442 u80 80),Z2030,Z2030⟩,Z3357⟩,⟨⟨Z478,(R Z5125 u126 126),Z478,Z478⟩,⟨Z1354,Z6416,Z1354,Z1354⟩,(R u45 Z2383 45),Z3595⟩,⟨⟨Z724,(R Z5586 u126 126),Z724,Z724⟩,⟨(R u93 Z1490 93),Z6586,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2616 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R Z5720 u112 112),Z785,Z785⟩,⟨(R u29 Z1510 29),(R Z6662 u116 116),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4462 u126 126),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1039 84) u116 116),Z6068,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7299 u80 80),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨Z357,(R (R Z4896 u112 112) u126 126),Z357,Z357⟩,⟨Z1209,Z6280,Z1209,Z1209⟩,⟨Z2156,Z7542,Z2156,Z2156⟩,Z3454⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R Z5256 u126 126),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1400,(R Z6470 u116 116),Z1400,Z1400⟩,(R u113 Z2507 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5855 u107 107) u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z6767,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2839 u103 103)⟩,⟨⟨Z265,Z4551,Z265,Z265⟩,⟨Z1107,Z6120,Z1107,Z1107⟩,⟨Z1940,Z7349,Z1940,Z1940⟩,(R Z3261 u128 128)⟩,⟨⟨Z378,(R (R Z4974 u76 76) u112 112),Z378,Z378⟩,⟨(R u84 Z1244 84),(R Z6314 u80 80),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2304 45),(R Z7718 u116 116),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3496⟩,⟨⟨(R Z587 u44 44),(R Z5438 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6510 u116 116),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2525 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4198,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z925 84),Z5956,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1627,(R Z6943 u80 80),Z1627,Z1627⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨Z291,(R Z4738 u76 76),Z291,Z291⟩,⟨Z1142,Z6184,Z1142,Z1142⟩,⟨(R u39 Z1983 39),(R Z7419 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3324⟩,⟨⟨Z429,Z5062,Z429,Z429⟩,⟨Z1319,Z6370,Z1319,Z1319⟩,(R u45 Z2330 45),Z3566⟩,⟨⟨Z692,(R Z5516 u112 112),Z692,Z692⟩,⟨(R u29 Z1473 29),Z6554,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2577 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4349 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z972 84),Z6012,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1736 u36 36),(R Z7079 u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z329,(R Z4811 u126 126),Z329,Z329⟩,⟨Z1172,Z6242,Z1172,Z1172⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7456 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3370⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5146 u126 126),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1358,(R Z6428 u116 116),Z1358,Z1358⟩,(R u45 (R u39 Z2393 39) 45),Z3615⟩,⟨⟨Z747,(R Z5606 u126 126),Z747,Z747⟩,⟨(R u93 Z1494 93),Z6594,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2681,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4062 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z789,(R Z5737 u106 106),Z789,Z789⟩,⟨(R u93 Z1531 93),Z6674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨Z218,(R Z4492 u107 107),Z218,Z218⟩,⟨(R u29 Z1044 29),Z6082,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7312,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z361,(R Z4908 u76 76),Z361,Z361⟩,⟨(R u56 Z1216 56),(R Z6294 u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2204,Z7573,Z2204,Z2204⟩,Z3460⟩,⟨⟨(R Z564 u107 107),(R Z5280 u112 112),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1407,Z6476,Z1407,Z1407⟩,(R u113 Z2512 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5879,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z6783 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z270,(R (R Z4675 u107 107) u112 112),Z270,Z270⟩,⟨Z1114,Z6130,Z1114,Z1114⟩,⟨Z1957,(R Z7385 u116 116),Z1957,Z1957⟩,(R u64 Z3268 64)⟩,⟨⟨Z383,(R Z4991 u76 76),Z383,Z383⟩,⟨(R u29 Z1266 29),(R (R Z6328 u80 80) u116 116),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2313 109),(R Z7804 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5459 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1441 84),Z6520,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2530 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4234 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z5980,Z936,Z936⟩,⟨(R (R Z1656 u80 80) u128 128),Z7029,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2916⟩,⟨⟨Z295,Z4751,Z295,Z295⟩,⟨Z1146,Z6194,Z1146,Z1146⟩,⟨(R u39 Z1990 39),(R Z7426 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3333⟩,⟨⟨(R u65 Z447 65),Z5072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z6382,Z1327,Z1327⟩,(R u45 Z2334 45),Z3578⟩,⟨⟨Z696,(R Z5530 u126 126),Z696,Z696⟩,⟨(R u29 Z1477 29),Z6562,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2588 49),Z3840⟩⟩,⟨⟨⟨Z146,Z4370,Z146,Z146⟩,⟨(R u84 Z1017 84),Z6032,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z1782 39),Z7147,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R Z3021 u60 60)⟩,⟨⟨Z340,Z4827,Z340,Z340⟩,⟨Z1182,Z6249,Z1182,Z1182⟩,⟨Z2045,(R (R Z7474 u80 80) u116 116),Z2045,Z2045⟩,Z3393⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5181 u107 107) u126 126),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1364,Z6436,Z1364,Z1364⟩,(R u45 Z2398 45),Z3632⟩,⟨⟨Z768,(R (R Z5645 u112 112) u126 126),Z768,Z768⟩,⟨(R u93 Z1498 93),Z6610,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2720 113),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22302 ok22302)
