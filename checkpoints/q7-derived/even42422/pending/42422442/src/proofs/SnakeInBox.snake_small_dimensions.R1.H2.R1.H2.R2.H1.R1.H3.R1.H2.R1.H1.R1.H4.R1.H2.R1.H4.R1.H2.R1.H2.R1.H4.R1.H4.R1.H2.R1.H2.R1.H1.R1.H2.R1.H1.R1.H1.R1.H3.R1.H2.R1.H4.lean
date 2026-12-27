import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 8781388850795878055956) (lf 57349)) (node (lf 3825606695) (lf 963864887921655852) (lf 1108016358136594480) (lf 3825606695)) (node (lf 14430036103) (lf 8265096213702441074752) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 130850138996784) (lf 1925227) (lf 1925227))) (node (node (lf 13355901063) (lf 3219847) (lf 1044926379994693664) (lf 13355901063)) (node (lf 855780147877691534) (lf 9297933719155262193694) (lf 140753058463824) (lf 855780147877691534)) (node (lf 14430150867) (lf 1130481580922486792) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488242360368) (lf 135250333057104) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 79724190736521) (lf 107213927071788) (lf 1153012775078117412) (lf 79724190736521)) (node (lf 105015777091751) (lf 819749695416352812) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1130504671069667342) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 6789149491433807593480) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118759605059732) (lf 954875282128011340) (lf 1107976775717486630) (lf 118759605059732)) (node (lf 8389107757) (lf 123156980039726) (lf 8389107757) (lf 8389107757)) (node (lf 140752589652184) (lf 130852286480416) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375389) (lf 8707836057283482812428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3490133) (lf 828744798566613014) (lf 1204359)) (node (lf 10920940896786848202788) (lf 954862086713409588) (lf 1044936275599687736) (lf 10920940896786848202788)) (node (lf 1044953874094915720) (lf 13690847308) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 95668451541038) (lf 891813885987192864) (lf 9597722763)) (node (lf 1466419) (lf 819741998834958366) (lf 1153056759033544792) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 137997836746760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 1130537662458789992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 918841538044854318) (lf 8560118002699601379364) (lf 1220629)) (node (lf 3825655861) (lf 7896125292435443646508) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 140746615554056) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960982613844549654) (lf 131954482479182) (lf 1107976775717748774) (lf 10551960982613844549654)) (node (lf 12953575607) (lf 9298077846437966217268) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 90170356006948) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 747675606019473422) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 59926672416781) (lf 12886081600) (lf 9003083065844430651448) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 14227767374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1062957274601717828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743109) (lf 1335440) (lf 1107994367903711264) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 7822338308443889827870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 698139315498287116) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 140754334679156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836371475) (lf 1135006073083625524) (lf 9076689887159191650340) (lf 47830836371475)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 738675561106538518) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 1062926485121400844) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 14362001475) (lf 1062950674377408560) (lf 352291)) (node (lf 106115624304824) (lf 138550545711156) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 891803996086911014) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 9076536752677232869390) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3244399) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 1008923973939626070) (lf 1107994367903793222) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 138552693194836) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268718) (lf 1130534361642156102) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9961448981879698046982) (lf 1008913529518686238) (lf 140753058463776) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 1130522263121756172) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 1044909887320227848) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532435) (lf 107215269249088) (lf 9003056033251550101540) (lf 118208171532435)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 123160269340830) (lf 10402267168) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326217) (lf 972854491231944716) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 819742003264143390) (lf 135247849717808) (lf 1368103)) (node (lf 11953868503918561476612) (lf 9298239977124063477814) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 140754334040102) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 9076770939857856561166) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 972858889278455828) (lf 548869)) (node (lf 7046897703) (lf 819750799357165614) (lf 140753998102576) (lf 7046897703)) (node (lf 15637995717) (lf 8265105220901695832128) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 135250333057072) (lf 16040943819) (lf 16040943819))) (node (node (lf 145136138895364) (lf 3441021) (lf 140748628738080) (lf 145136138895364)) (node (lf 1071961176664227982) (lf 9297942726354516951070) (lf 1108016358136594512) (lf 1071961176664227982)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 17181925456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948684) (lf 1080971124496269356) (lf 90165322580004) (lf 9731948684)) (node (lf 135802102669463) (lf 9297978762848117375020) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007691) (lf 85221681266702) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 8560118003799113007142) (lf 1302683)) (node (lf 16980123837) (lf 7896026217641687826484) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 17181138976) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3424599) (lf 140747554947094) (lf 1335435)) (node (lf 3154485291) (lf 918834389206007862) (lf 1107986671322398776) (lf 3154485291)) (node (lf 5302231115) (lf 116561923440716) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 1071957876786708536) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 105564056191040) (lf 1062950674377408544) (lf 13624270987)) (node (lf 12282405043) (lf 8855256897381701435422) (lf 9076897090125446414440) (lf 12282405043)) (node (lf 134704470204565) (lf 1130531058946473992) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 1071986464089030764) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704425477) (lf 1080959579020197934) (lf 9076626836764408348708) (lf 5704425477)) (node (lf 466999) (lf 112161729380396) (lf 466999) (lf 466999)) (node (lf 9224371956932425629850) (lf 137998641790996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 1153022668803866632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 855771350710796430) (lf 1597518) (lf 9003056034351061729318) (lf 855771350710796430)) (node (lf 12819292319) (lf 8265096207105371308084) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1062939682415673380) (lf 1990851) (lf 1990851)) (node (lf 3440941) (lf 140747018076174) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 882787994900496406) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 1080976070419546188) (lf 972885277557784644) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 14362001486) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856897103) (lf 1130537660042870852) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 774698310208405636) (lf 783715955963707422) (lf 129749620490272) (lf 774698310208405636)) (node (lf 134702591025331) (lf 9298077834343338311710) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 747682759690207244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 8559919828922833928200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777031044682629126) (lf 12080144436) (lf 1071946878650286116) (lf 10256777031044682629126)) (node (lf 417835) (lf 9298239971626505338924) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 1130511268676403222) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 738667307924226060) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 15033172035) (lf 140749836845104) (lf 1400995)) (node (lf 140750441922744) (lf 8855301946572114755638) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 972868789379727398) (lf 15906676901) (lf 15906676901)) (node (lf 3522869) (lf 1153012773601722382) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 828752495148040224) (lf 4764852231)) (node (lf 26941189316623) (lf 1135039057157390448) (lf 9076861042636729712710) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 131955757547606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387275) (lf 1135014319085289502) (lf 1108019656671526944) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 131951999451166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1071941932861472780) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913385) (lf 6125057697579801018376) (lf 7986913385) (lf 7986913385))) (node (node (lf 10134659209) (lf 963875879145463872) (lf 9076870031144286797860) (lf 10134659209)) (node (lf 2056363) (lf 8855355985369596788782) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 107760394469408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 828739302619283468) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 954849992085504030) (lf 1071975465952673840) (lf 100617059360903)) (node (lf 14295867589) (lf 7822338327135587500096) (lf 14295867589) (lf 14295867589)) (node (lf 16577847527) (lf 138001863180336) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 9076870019049658892302) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3539279) (lf 8707691946493453205524) (lf 548883)) (node (lf 7046832165) (lf 954858788178526254) (lf 8560172056890246201400) (lf 7046832165)) (node (lf 15637995657) (lf 8855446067257749012544) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930637) (lf 17181925424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731907717) (lf 3383707) (lf 118753161773088) (lf 9731907717)) (node (lf 4362477615) (lf 810734799580200990) (lf 9076843038133824847960) (lf 4362477615)) (node (lf 64327403610181) (lf 137997836484616) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 1130534362850115672) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 11544059948) (lf 1071946878650023972) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1062934733740933134) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 828737101985349640) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4093812749) (lf 13690830915) (lf 7305793449980110340134) (lf 4093812749)) (node (lf 1135012671898681516) (lf 7527136372163099492404) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 90170355744804) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7231862349700968775702) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 12214992950) (lf 9076770962947600744504) (lf 11745452171)) (node (lf 15772246155) (lf 9298167931624653324364) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 140749837656120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167489035) (lf 13087408206) (lf 107757508788256) (lf 5167489035)) (node (lf 16308953267) (lf 864777995108745246) (lf 1153056760375722092) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1130534357481406472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 1108015261108060268) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295408787) (lf 11677491246) (lf 7969876235535350530084) (lf 14295408787)) (node (lf 532537) (lf 1080958476085739564) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 137998642053140) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 1153049057083326472) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 9076870032243798425638) (lf 8191210140077751713934)) (node (lf 96716463925156082222497824) (lf 8265105214304626065460) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315726437) (lf 1107975676541976612) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 7231862345302922264590) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 140747555078166) (lf 11074117765)) (node (lf 103915460010125) (lf 117657408553038) (lf 8707836088069808390212) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 16912449614) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143666995278) (lf 140754334285892) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 864780749256523806) (lf 1044953867785797664) (lf 918828891447050372)) (node (lf 103916265447573) (lf 1080950779504345118) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 828747552983023628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 6124958618387998687240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 8560262117887677497380) (lf 12282159251)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 1044920335768289302) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 16107044931) (lf 140750642249776) (lf 88255274414894044026257412)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1062940781927301158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 8560117990604973473806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 1044925280483049504) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 6641602572536254922782) (lf 1062968266563715152) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 138553498501216) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 138004279394384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 7231871364596804927524) (lf 96217938911371)) (node (lf 65424767508503) (lf 8264925065921484406828) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 140754333827084) (lf 15101272279) (lf 15101272279)) (node (lf 7986815033) (lf 738665111048454152) (lf 7986815033) (lf 7986815033))) (node (node (lf 14563860617) (lf 1135012670153392192) (lf 828753594659766310) (lf 14563860617)) (node (lf 4362575925) (lf 1080959575597367342) (lf 4362575925) (lf 4362575925)) (node (lf 12986944727638820388896) (lf 10402529312) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260687) (lf 9002839847275296391180) (lf 3260687) (lf 3260687))) (node (node (lf 1035927981531652258) (lf 1134993977180651550) (lf 1071984262045827120) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 9298077853035035983936) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 16844980272) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 738671705165398036) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 9076861015148939018260) (lf 1204357)) (node (lf 3825606665) (lf 819754097892048948) (lf 7969885253729721565240) (lf 3825606665)) (node (lf 15638143113) (lf 138551351017536) (lf 15638143113) (lf 15638143113)) (node (lf 110016824881924623630630988) (lf 1130512370469748792) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1006739467) (lf 86871082819614) (lf 134148203610144) (lf 1006739467)) (node (lf 7583703085) (lf 9297969747952281223198) (lf 1153051261475323992) (lf 7583703085)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1062977065811017832) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 864786790262095907) (lf 7231952429390097743908) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1098963530759962638) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 1044909887320358920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279072875734794252) (lf 117653516173347) (lf 9076689888258703278118) (lf 1279072875734794252)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 828752499644497956) (lf 1876131) (lf 1876131)) (node (lf 3244321) (lf 1153056753933271052) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 1417261) (lf 963875883037933632) (lf 9076843020541638803512) (lf 1417261)) (node (lf 59928820162629) (lf 138552156323916) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167116) (lf 138001863278660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797121270128132100) (lf 123158389719136) (lf 1107993268392067104) (lf 9887797121270128132100)) (node (lf 29140480991253) (lf 8855301933377975222302) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 140747891343368) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576213) (lf 1130537662861443182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670933) (lf 954862087988478004) (lf 8560181053094384680996) (lf 14295670933)) (node (lf 12953526453) (lf 9298113870836938735660) (lf 12953526453) (lf 12953526453)) (node (lf 761941) (lf 1130533258775068692) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 738667307118886924) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6510092321) (lf 14227767363) (lf 882806686598234160) (lf 6510092321)) (node (lf 11806208975238511067168) (lf 9298167918430513791028) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852564549) (lf 828753601303609382) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 8560027918612425900046) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 972859988790345750) (lf 13221798021)) (node (lf 846771849111306380) (lf 1179726) (lf 9076843027138708570180) (lf 846771849111306380)) (node (lf 44535523139655) (lf 9298167936022699835476) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43432789794827) (lf 107212987547678) (lf 140751984590880) (lf 43432789794827)) (node (lf 103915996881045) (lf 8855392005370522796062) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 891797947766325260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 738665108095631368) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429708439) (lf 13087719478) (lf 9076770951952484466724) (lf 14429708439)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 1130534358420930582) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 9002758782482003574796) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049378) (lf 16913031292) (lf 140750776483888) (lf 1026919682631049378)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1098969578946330662) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 1071934784022380558) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 1107975676205760544) (lf 10134610055)) (node (lf 131403384971431) (lf 774706002561171486) (lf 1062977062656868432) (lf 131403384971431)) (node (lf 1513271053890756686) (lf 130852286586990) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 130850138996816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783705509597364358) (lf 918828887084204067) (lf 8560036937906308562980) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 7822230229749414133804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777877) (lf 1130494775464869902) (lf 1777877) (lf 1777877)) (node (lf 7852466233) (lf 9002749773083725561864) (lf 7852466233) (lf 7852466233))) (node (node (lf 14564139157) (lf 13087801408) (lf 1044926379994775590) (lf 14564139157)) (node (lf 4094074925) (lf 8265105211006091182126) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 118755510911008) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277077) (lf 1044912086343876620) (lf 3277077) (lf 3277077))) (node (node (lf 3288653861) (lf 864785696119324716) (lf 1071986461069115440) (lf 3288653861)) (node (lf 12027664488512300269574) (lf 1080969471202017344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 925801) (lf 138004279394352) (lf 925801) (lf 925801)) (node (lf 3227975) (lf 738671705970737172) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 9002749779680795328532) (lf 90117)) (node (lf 3288653833) (lf 1080958478233501740) (lf 140753461166128) (lf 3288653833)) (node (lf 15503777927) (lf 8855392024062220468288) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 138004682096688) (lf 7449976939) (lf 7449976939))) (node (node (lf 13356032135) (lf 3375485) (lf 1071947978161569824) (lf 13356032135)) (node (lf 1071961176664260774) (lf 94568603549726) (lf 1071986461069115472) (lf 1071961176664260774)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 13577312604388730732592) (lf 135248185573456) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 79724123619464) (lf 954857689941966892) (lf 828752495148138532) (lf 79724123619464)) (node (lf 135802505339063) (lf 7896026213243641315372) (lf 135802505339063) (lf 135802505339063)) (node (lf 778323) (lf 882790748645785614) (lf 778323) (lf 778323)) (node (lf 1693417238545760312) (lf 7231871349203642138632) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972878684649324680) (lf 954875284275494988) (lf 140748628820006) (lf 972878684649324680)) (node (lf 1024061) (lf 131953073193006) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 138005084799008) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 9002983962463372509196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3539285) (lf 891795194289324054) (lf 1335431)) (node (lf 10920940896786848202760) (lf 1135006071808557108) (lf 1062950674377605176) (lf 10920940896786848202760)) (node (lf 127557845958792) (lf 7896161338824648720460) (lf 127557845958792) (lf 127557845958792)) (node (lf 139104127639757) (lf 1130531062167699512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 98966986424372) (lf 101160438923296) (lf 11476770955)) (node (lf 3691421747) (lf 7822239229252087496734) (lf 8781713156148537688168) (lf 3691421747)) (node (lf 119311307530437) (lf 972862740790706184) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 1108013062084804712) (lf 16309182643) (lf 16309182643))) (node (node (lf 3556941843) (lf 107214061289518) (lf 8707691955289546227748) (lf 3556941843)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 828737103596027912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613844549646) (lf 138551552344142) (lf 140748629082150) (lf 10551960982613844549646)) (node (lf 12953575599) (lf 112162266251316) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 972867689868099620) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 78068547059726) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 747680004737122326) (lf 4630683653)) (node (lf 59926403915789) (lf 112159850348620) (lf 9076870042139403075640) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 1008923970718318670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 1130533261996294212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112709673787525) (lf 1179715) (lf 140750776483872) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 140753998143606) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836371463) (lf 1135014320561684532) (lf 972867685371740196) (lf 47830836371463)) (node (lf 516147) (lf 8855446056262632734764) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 747682760361295894) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 1098955282677235724) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 14362894422) (lf 1071957873766367280) (lf 417827)) (node (lf 1153027620231151800) (lf 7527136373262611120182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 747675606690611214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 9076897045045469675542) (lf 4764803079)) (node (lf 1062952877763625100) (lf 1080981567977685078) (lf 8560262136579375169606) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 9298167937122211463254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957436235950) (lf 1098987171132375110) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9961593105863866925062) (lf 1080953531370700830) (lf 1099008059235991584) (lf 9961593105863866925062)) (node (lf 9002857885867424759956) (lf 9298122870339612098590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 1044920335097200652) (lf 6510288983) (lf 6510288983)) (node (lf 135805928128694) (lf 1098953083653980168) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985488007) (lf 954868685058244672) (lf 9076843009546522525732) (lf 100615985488007)) (node (lf 1466523) (lf 105564793733166) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 8254783520) (lf 1843297) (lf 1843297)) (node (lf 3358987) (lf 1098955282677366796) (lf 3358987) (lf 3358987))) (node (node (lf 3691372583) (lf 864777999537930270) (lf 17180524592) (lf 3691372583)) (node (lf 11953940561512599404548) (lf 131953610063926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 101165472088112) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 9003056021156922195982) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3408207) (lf 1098959680723877908) (lf 90119)) (node (lf 7046750217) (lf 864786795630952494) (lf 7305793459875714990136) (lf 7046750217)) (node (lf 13356277897) (lf 8855401031261475225664) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234301610) (lf 135248185573424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907719) (lf 3473789) (lf 101158828245024) (lf 9731907719)) (node (lf 3288719405) (lf 95668115193886) (lf 140753998102608) (lf 3288719405)) (node (lf 1744981) (lf 747682759421771784) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1130531064315183192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948680) (lf 1135001672419213347) (lf 972867685371478052) (lf 9731948680)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 137998239399950) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 1135019264605519907) (lf 8707691956389057855526) (lf 1269907)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 17181925408) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 9003056020057410568204) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3490135) (lf 6125057705276382412822) (lf 1597579)) (node (lf 11745468587) (lf 100065222443062) (lf 8560262128882793775160) (lf 11745468587)) (node (lf 7181295691) (lf 9298122895628379537484) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823917) (lf 1130534360702631992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 107215269789760) (lf 1098979471933243424) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9297978755151535980574) (lf 9076870070726705397868) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1062934733338279944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 1130534364192292972) (lf 7852679221) (lf 7852679221))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 1153022670682914852) (lf 5704687637)) (node (lf 4362543157) (lf 954857684640317484) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 891797948303196180) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1044909887320621064) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999886538786652302) (lf 963886874261880899) (lf 1153049059096592422) (lf 999886538786652302)) (node (lf 12819226783) (lf 8855392017465150701620) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 6125057700878335901710) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 891795194289455126) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 1135019265948090444) (lf 1044942872669454404) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 15033172046) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 1107993268728021060) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918813498284261508) (lf 810737553727979550) (lf 134148203872288) (lf 918813498284261508)) (node (lf 99517816152213) (lf 112160789856286) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1130494775330652172) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513849524) (lf 9002641686692668473352) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777044238822162438) (lf 13087703092) (lf 1098968476817162276) (lf 10256777044238822162438)) (node (lf 1007667) (lf 131952938975276) (lf 1007667) (lf 1007667)) (node (lf 16980353229) (lf 891797948437413910) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 6789140486433576091660) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 15033983072) (lf 972885277557686320) (lf 1466531)) (node (lf 140750441906360) (lf 9298023804341949300790) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 1130522264866586662) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 78070694674446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 891802890870751264) (lf 2617434119)) (node (lf 61026184060967) (lf 16107307120) (lf 9076870049835984470086) (lf 61026184060967)) (node (lf 53331750412365) (lf 138552827412566) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 140754334302278) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87420906365063) (lf 10940039198) (lf 140753863868448) (lf 87420906365063)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130534357749841932) (lf 14564384981) (lf 14564384981)) (node (lf 7986913369) (lf 738665108900970504) (lf 7986913369) (lf 7986913369))) (node (node (lf 12416376981) (lf 963877535526600768) (lf 9076897052742051069988) (lf 12416376981)) (node (lf 2056347) (lf 112161863598126) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517664) (lf 138001863180320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293453) (lf 7969822179145682452492) (lf 3293453) (lf 3293453))) (node (node (lf 127005875364007) (lf 963857191340261406) (lf 1108004263508508720) (lf 127005875364007)) (node (lf 13758931077) (lf 7896125303430559924288) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 108862053597232) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 9076897040647423164430) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 3825508361) (lf 1080959577745129518) (lf 8707746009480191049784) (lf 3825508361)) (node (lf 15638143173) (lf 123158187999296) (lf 15638143173) (lf 15638143173)) (node (lf 68727060930605) (lf 882806692436803640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731907717) (lf 116561319460899) (lf 127550328537120) (lf 9731907717)) (node (lf 7583703087) (lf 7822230222052832739358) (lf 1153049062452035672) (lf 7583703087)) (node (lf 48933972254741) (lf 828747552714588168) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 1130537661385048152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 11543273516) (lf 1098968476816900132) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1071941932995690510) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 882780298319101960) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1279055281669701644) (lf 13691805772) (lf 7969876236634862157862) (lf 1279055281669701644)) (node (lf 1564735) (lf 864790089736650804) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 90168208261156) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3342681) (lf 7305649325995941199894) (lf 1089541)) (node (lf 15772016811) (lf 918839886764146752) (lf 8707908139066776682552) (lf 15772016811)) (node (lf 1053954476615417994) (lf 123158993305676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 891820488761327684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020005381) (lf 116561319952468) (lf 972885277557686304) (lf 3020005381)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 9076897093423981297774) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 1130537656016338952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564533) (lf 1130538762238869612) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 13087653934) (lf 8560172045895129923620) (lf 117110136283283)) (node (lf 106115288719541) (lf 1135001672419491884) (lf 106115288719541) (lf 106115288719541)) (node (lf 794717) (lf 1044920335634071572) (lf 794717) (lf 794717)) (node (lf 141303419248833) (lf 9076861008551869251592) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 4362346527) (lf 1135023665269669972) (lf 1153052357631524902) (lf 4362346527)) (node (lf 11806208975238779568176) (lf 8855401024664405458996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 140748495478820) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 7305649321597894688782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 891795194960723990) (lf 13221601413)) (node (lf 130304812884133) (lf 123154966773838) (lf 9002983993249698086980) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 8855401042256591503444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 108862053679174) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 1062968266563715104) (lf 918828891648401540)) (node (lf 101716973625493) (lf 1134993975838097438) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1130504670935449612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 639585917098639368) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 963870381587324982) (lf 8707836070477622345764) (lf 14429642899)) (node (lf 1548459) (lf 7527091332868290822190) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130531059885998102) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 9002749775282748817420) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 16107724912) (lf 108857020432432) (lf 99517413499013)) (node (lf 680003) (lf 12214452278) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8781478919489890746382) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 1062939679260966944) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 6715389548831227346974) (lf 1071975465952673872) (lf 91277957943850287122169894)) (node (lf 1513262256791076940) (lf 138554572243056) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856716849) (lf 129752774836304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96217938911367) (lf 878297596391964716) (lf 7305658340891777351716) (lf 96217938911367)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777879) (lf 85221680873486) (lf 1777879) (lf 1777879)) (node (lf 7986683961) (lf 7969732104954111623176) (lf 7986683961) (lf 7986683961))) (node (node (lf 14564139159) (lf 1135014321366990912) (lf 882796790993518630) (lf 14564139159)) (node (lf 4362575917) (lf 11677581358) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 8255045664) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 9076626823570268815372) (lf 3326223) (lf 3326223))) (node (node (lf 1035923583015338118) (lf 10604380190) (lf 1099005860212703280) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 118757658394672) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 81367081943060) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 9076870022348193775636) (lf 1335429)) (node (lf 7046897713) (lf 864790094165835828) (lf 8560181064089500958776) (lf 7046897713)) (node (lf 127557845958852) (lf 963882476215320652) (lf 127557845958852) (lf 127557845958852)) (node (lf 110016382146554406048989228) (lf 101165472284728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885787659) (lf 107212988088350) (lf 135247849455648) (lf 2885787659)) (node (lf 62126769446957) (lf 98966650126366) (lf 9076870059731589120088) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 891797947497889800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 7305739405685070168100) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1130537656418992142) (lf 2056415) (lf 2056415)) (node (lf 141304224719069) (lf 1062924286098276360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 117653516173379) (lf 1044926379995037734) (lf 1302559)) (node (lf 4228309039) (lf 9298023803242437673012) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 882795697320525860) (lf 1925351) (lf 1925351)) (node (lf 3277089) (lf 6051198666989325418510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 8707601875600417259542) (lf 4630585349)) (node (lf 59926403964941) (lf 1008911879311720512) (lf 1153049060304551992) (lf 59926403964941)) (node (lf 44535388872717) (lf 963886874261880910) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 1130522266879852612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743115) (lf 138549405024380) (lf 140750642249760) (lf 95117487743115)) (node (lf 64325255864341) (lf 9298023791147809767454) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 140754333794312) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 954870335466537012) (lf 8707755005684329529380) (lf 954862087049461892)) (node (lf 105565532897460) (lf 116559775957036) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 76969035431948) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1297089473536073758) (lf 14228676692) (lf 101160438923312) (lf 1297089473536073758)) (node (lf 11806208974138999439392) (lf 123157382692916) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 6778560549) (lf 1130504672680280102) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8707601871202370748430) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 1107967979624726550) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 1080980468466057300) (lf 9076861041537218084932) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 123159530176596) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 1130531063107223622) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 25840603750407) (lf 954852741804097566) (lf 1062977062656868384) (lf 25840603750407)) (node (lf 134702859460757) (lf 9298113863140357341214) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 85221547048972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 747672307484590088) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159239) (lf 918839888039215168) (lf 1153040262869221412) (lf 12282159239)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 9076545758776975998988) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 774706006990356510) (lf 127550328799280) (lf 1026915284114751620)) (node (lf 1728707) (lf 9298122883533751631926) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8560262105793049591822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 140748494503968) (lf 11208351879)) (node (lf 105015105872015) (lf 7822194193255813709854) (lf 1071984262045827152) (lf 105015105872015)) (node (lf 1513271053890756684) (lf 698134917183275016) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129454063665) (lf 138004682096720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783713206245908618) (lf 918828892922937388) (lf 8707610890496253411364) (lf 783713206245908618)) (node (lf 101717107957927) (lf 7896017206044386557996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 85221681004558) (lf 1843417) (lf 1843417)) (node (lf 7047159865) (lf 9076536749378697986056) (lf 7047159865) (lf 7047159865))) (node (node (lf 14564139145) (lf 112155421147171) (lf 1062940778772693030) (lf 14564139145)) (node (lf 499765) (lf 9298122879135705120814) (lf 499765) (lf 499765)) (node (lf 1153045214564942040) (lf 127553751547936) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162391) (lf 1062926485121794060) (lf 3162391) (lf 3162391))) (node (node (lf 3825524773) (lf 918828891647868972) (lf 1108015258624950320) (lf 3825524773)) (node (lf 12027736546106338197510) (lf 1135012667535769664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 129752774836272) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 9076536755975767752724) (lf 155653)) (node (lf 7046832167) (lf 1135001673762045996) (lf 1108019656671526960) (lf 7046832167)) (node (lf 1035945575395639430) (lf 9298113881832055013440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 134150821412912) (lf 16040960235) (lf 16040960235))) (node (node (lf 7305658333200028598407) (lf 3391869) (lf 1098969576328445984) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 7084333437505344225310) (lf 1108015258624950352) (lf 1071952929991475342)) (node (lf 14295916691) (lf 698140414741495816) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 138005219033168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 882795691481890852) (lf 79724123619464)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 1130511268139532302) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 747672310303211528) (lf 1024123) (lf 1024123))) (node (node (lf 118759605059720) (lf 963882483530252364) (lf 7231952430489609371686) (lf 118759605059720)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 135250333057056) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 9076770938758344933388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3359063) (lf 82468741054486) (lf 1597575)) (node (lf 10920940896786848186376) (lf 12080775220) (lf 1071957873766563896) (lf 10920940896786848186376)) (node (lf 127557845942408) (lf 8265096220299510841420) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104127639725) (lf 1062950677531951160) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 100065222246435) (lf 972878680487821344) (lf 13624254603)) (node (lf 7717953587) (lf 7896026205547059920926) (lf 9076861061328427384936) (lf 7717953587)) (node (lf 134704738771141) (lf 1130522262853320712) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 963865988708352046) (lf 8781478931584518651940) (lf 5704425491)) (node (lf 4362543159) (lf 8855355984270085161004) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 8560117987306438590472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777367054) (lf 1335374) (lf 9076770953051996094502) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 12080234548) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 1071934784021987342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 9076545764274534137878) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 954875280852942924) (lf 9076897063737167347768) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 1080981565829988430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1071964473856475204) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1597584) (lf 118753162035232) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 8265060166213724373022) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 85221546655756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 630578717843881992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 12080021539) (lf 1044925280483409956) (lf 47832447049751)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 85222217875478) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 1107962482066194444) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1098979471933243440) (lf 1351843)) (node (lf 1153027620231151800) (lf 864791189248278582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 91269867634726) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 747675608838094862) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3309935) (lf 747687700647411744) (lf 1543626759)) (node (lf 1433647) (lf 14362476630) (lf 9002983994349209714758) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 123159664394326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407344877742) (lf 1130537660177088582) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961593105864873598982) (lf 1080971123556745246) (lf 1108015258624950304) (lf 9961593105864873598982)) (node (lf 9002839869819446395028) (lf 117658348077086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 1130531059214909452) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 1107960283042938888) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 954870336271843392) (lf 1153049058962374692) (lf 118209782210711)) (node (lf 2056371) (lf 918829986730311726) (lf 2056371) (lf 2056371)) (node (lf 53332555800657) (lf 101165472088096) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 1107962482066325516) (lf 3178765) (lf 3178765))) (node (node (lf 3154436103) (lf 918821195066474526) (lf 1044953867785797680) (lf 3154436103)) (node (lf 11953940565910645915652) (lf 138550679928886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 138001057775664) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 9076861011850404134926) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 1107966880112836628) (lf 548871)) (node (lf 3825606693) (lf 918829991159496750) (lf 882806687403638840) (lf 3825606693)) (node (lf 15638143175) (lf 9298122889031309770816) (lf 15638143175) (lf 15638143175)) (node (lf 1941613) (lf 138005219033136) (lf 1941613) (lf 1941613))) (node (node (lf 9731907719) (lf 3506557) (lf 107756703318048) (lf 9731907719)) (node (lf 35737416622125) (lf 6715425577628246376478) (lf 8707908156658962727000) (lf 35737416622125)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1062968269717995608) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731932296) (lf 1135001675037114412) (lf 1044925280483147812) (lf 9731932296)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 1135019267223158860) (lf 9002839861568947552294) (lf 1269899)) (node (lf 16980091061) (lf 9297978767246163886132) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 747687708499165220) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 9076842996352382992396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3178841) (lf 738672805482364950) (lf 1335443)) (node (lf 11611234443) (lf 954863186225037366) (lf 8707836081472738623544) (lf 11611234443)) (node (lf 15772262603) (lf 117661435084876) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 1130537659237564472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 112161125957708) (lf 1107986671322202144) (lf 1155085)) (node (lf 16308936883) (lf 100066161770526) (lf 9076897092324469669996) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 1130533257969762312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 1099008061853302892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981059645083369476) (lf 11677319203) (lf 7305793448880598712356) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 963864884029276204) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1130512368053829652) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 8707908112678497615880) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 9076861025044543668262) (lf 999903581552459926)) (node (lf 1581121) (lf 9298113875234985246772) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1130537657895387172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 738668407435853838) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 972859988790083606) (lf 13221568645)) (node (lf 130303739125925) (lf 13691387980) (lf 140750642348100) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 1135039055815114830) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076637231) (lf 1130538759554515012) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7527046280383705464964) (lf 878300893987373086) (lf 135247849717792) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 954849988058923038) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 85221546786828) (lf 119311441649815) (lf 119311441649815)) (node (lf 1103514964915290292) (lf 9076428662987640897544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777044239291965446) (lf 864791188308672547) (lf 1107975676206120996) (lf 10256777044239291965446)) (node (lf 11585104751533025017898) (lf 138550008840236) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1135039060579942512) (lf 1098986069003108400) (lf 1351717)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1044926383417786406) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 1071934784022118414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 90165322481696) (lf 4764917767)) (node (lf 61026184060943) (lf 16912613500) (lf 9076897071433748742214) (lf 61026184060943)) (node (lf 62127843434573) (lf 9298240000213807661152) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 138003205521488) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96216999387271) (lf 10603749406) (lf 747687701318516772) (lf 96216999387271)) (node (lf 31339772698647) (lf 7084333445201925619756) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 1130537656284774412) (lf 14564384981) (lf 14564384981)) (node (lf 7986913337) (lf 6789140484234552836104) (lf 7986913337) (lf 7986913337))) (node (node (lf 14563860629) (lf 1008911880586788928) (lf 1153055656032239652) (lf 14563860629)) (node (lf 9224227824150015983770) (lf 954858784151945262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600452128) (lf 108862053597216) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162383) (lf 8560117989505461846028) (lf 3162383) (lf 3162383))) (node (node (lf 127005875298439) (lf 1008893187614048286) (lf 140751984590896) (lf 127005875298439)) (node (lf 15369674949) (lf 8265060184905422045248) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 138001997414448) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 6051207677487115059220) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 9002902902068126203924) (lf 1106053)) (node (lf 7046897701) (lf 1135002773273673774) (lf 9002893914660080746552) (lf 7046897701)) (node (lf 14564237449) (lf 9298239982621621616704) (lf 14564237449) (lf 14564237449)) (node (lf 62129722466349) (lf 1130511270958104632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1122437) (lf 86871082557470) (lf 129749620228128) (lf 1122437)) (node (lf 62126769446959) (lf 7896017198347805163550) (lf 9003074076237361938520) (lf 62126769446959)) (node (lf 64327403610133) (lf 1130504670667014152) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 1108004263844298840) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013707411) (lf 13087637548) (lf 1107975676205858852) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1071934784895041550) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 74772159791112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1279072875734892564) (lf 116553870327843) (lf 8560172046994641551398) (lf 1279072875734892564)) (node (lf 4362592311) (lf 7822284277342989189172) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 137999715532836) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 9076870017950147264524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3359067) (lf 738672807629848598) (lf 872488965)) (node (lf 15771984011) (lf 105562780581952) (lf 8781695115361749106744) (lf 15771984011)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1130512371275055172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489029) (lf 117657408553027) (lf 1062957271447273504) (lf 5167489029)) (node (lf 8929043885775664726162) (lf 7896071241543333707806) (lf 1153056760509939822) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 1107970729612066824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852433461) (lf 140754334613612) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147925125) (lf 864790095440904244) (lf 891802891542118436) (lf 12147925125)) (node (lf 12416639157) (lf 11543363628) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 9003083039456151584776) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6509830175) (lf 1135023667417153620) (lf 9076897053841562697766) (lf 6509830175)) (node (lf 11806208975238779568160) (lf 9298122882434240004148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 91269867372582) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 738668409583337486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 8560181045397803286550) (lf 11074183301)) (node (lf 130303739076749) (lf 131951059927118) (lf 8707908145663846449220) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9298122900026426048596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 138001997496390) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1171471) (lf 918823944785068062) (lf 1098997064119549984) (lf 1171471)) (node (lf 134702591025317) (lf 10603839518) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 882790748511567884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 8559928836122088685576) (lf 7986896983) (lf 7986896983))) (node (node (lf 10671546503) (lf 12215148598) (lf 8781623046772594769956) (lf 10671546503)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 1062934734277804054) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 747674507178983436) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 16912769148) (lf 972886377069330480) (lf 125906229502117)) (node (lf 1614019) (lf 7896161326730020814902) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 9002839848374808018958) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 1071946878649925664) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 7084324430306089467934) (lf 1098997064119550032) (lf 91277957943850287122169870)) (node (lf 1513271052884099148) (lf 85221278965768) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129722695761) (lf 138004547862608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6420178585566483398790) (lf 810742501865848876) (lf 747687703466000420) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272277) (lf 738675560569667598) (lf 15101272277) (lf 15101272277)) (node (lf 7852597337) (lf 8560027915313891016712) (lf 7852597337) (lf 7852597337))) (node (node (lf 12416360585) (lf 12886237248) (lf 91264834207782) (lf 12416360585)) (node (lf 532541) (lf 7896161322331974303790) (lf 532541) (lf 532541)) (node (lf 141302345474265) (lf 16844980256) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178773) (lf 7969876222341210996748) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981061849222) (lf 783720902826508332) (lf 1108013059601662000) (lf 1035927981061849222)) (node (lf 1630279) (lf 954868679756595264) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 138003205521456) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1107966880112705556) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 738672804677025814) (lf 1597573)) (node (lf 7046832137) (lf 918833289694380084) (lf 9002902921859335503928) (lf 7046832137)) (node (lf 118760544960648) (lf 1080976068271784012) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104396091627) (lf 138001057972280) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 94568939913260) (lf 17180262432) (lf 5033271307)) (node (lf 7583834161) (lf 7084369466302363254814) (lf 1153052360986968152) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 1130512367248523272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 918829986595848227) (lf 828752496758816804) (lf 14161436819)) (node (lf 1515577) (lf 918828887218683948) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130538755930636302) (lf 1826971) (lf 1826971)) (node (lf 141304224719037) (lf 1071931485487235080) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18144022421519) (lf 117660831105102) (lf 1071947978161913894) (lf 18144022421519)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 6051207674188580175886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 8781388851895389683734) (lf 1409392645)) (node (lf 26941055082509) (lf 1080969473349779520) (lf 9003074058645175894072) (lf 26941055082509)) (node (lf 59928820162573) (lf 1080980466318344270) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 1044942876092203076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787531) (lf 138551552508028) (lf 108857020432416) (lf 112709673787531)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 140754334629998) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 963869282075697204) (lf 8781541981979301953572) (lf 1237015)) (node (lf 516157) (lf 8855401020266358947884) (lf 516157) (lf 516157)) (node (lf 761933) (lf 1130534358286712852) (lf 761933) (lf 761933)) (node (lf 141303352131776) (lf 882782497342226444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 303139) (lf 1135024766928781398) (lf 972878680487821360) (lf 303139)) (node (lf 141300197744825) (lf 9298239976024551850036) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733)) (node (lf 3326257) (lf 8781388847497343172622) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3342701) (lf 8560262110191096102934) (lf 1105927)) (node (lf 1062944631225090188) (lf 1135023663994601556) (lf 1153051260133146692) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 9298239993616737894484) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 1062958374113345606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43432789794823) (lf 954870333990141982) (lf 1099005860212703264) (lf 43432789794823)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 137998105182220) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 74770012176392) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429642887) (lf 918841539252813888) (lf 8707908128071660404772) (lf 14429642887)) (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 90170355646496) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 828739301008605196) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 783713206245113886) (lf 129749620490288) (lf 1026919682161262724)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 8781623034677966864398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 91262686642208) (lf 13355835527)) (node (lf 131404458746023) (lf 7895981169550786134046) (lf 1099005860212703312) (lf 131404458746023)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 134150821412944) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783713206245908614) (lf 918841537910636588) (lf 9002758795676143108132) (lf 783713206245908614)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 137998239137806) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 1153011673687425032) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101165137297544) (lf 112161125417036) (lf 1071947978161651750) (lf 101165137297544)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 138004279394336) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211543) (lf 140746884251660) (lf 3211543) (lf 3211543))) (node (node (lf 2617548809) (lf 94567664304172) (lf 140753326932016) (lf 2617548809)) (node (lf 12027736550504384708614) (lf 12885540928) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 138004547862576) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 738671708118220820) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 891794094777827348) (lf 286725)) (node (lf 3825524745) (lf 11543904300) (lf 140753863868464) (lf 3825524745)) (node (lf 14564253893) (lf 116561118134336) (lf 14564253893) (lf 14564253893)) (node (lf 15906726059) (lf 138005084799024) (lf 15906726059) (lf 15906726059))) (node (node (lf 1122313) (lf 3416479) (lf 1107976775717404704) (lf 1122313)) (node (lf 1071961176664260750) (lf 8264925058224903012382) (lf 140753326932048) (lf 1071961176664260750)) (node (lf 16309215443) (lf 85221278220296) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 17181139024) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 1080958476085461027) (lf 891802890870849572) (lf 79724123619464)) (node (lf 135802102669479) (lf 8855256905078282829868) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007699) (lf 1130512367651176462) (lf 1007699) (lf 1007699)) (node (lf 2072827) (lf 7969741112153366380552) (lf 2072827) (lf 2072827))) (node (node (lf 118759605043336) (lf 1008918479804039244) (lf 828753596270444582) (lf 118759605043336)) (node (lf 12953559213) (lf 7822239241346715402292) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 138005219033120) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 1153040261258608652) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1107967979624333334) (lf 1204363)) (node (lf 1400875) (lf 864791193677463606) (lf 1098979471933440056) (lf 1400875)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1130533261190987832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 105562780467235) (lf 1044936275599491104) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 8264961087021922041886) (lf 9076870068527682142312) (lf 92487031301390908245950482)) (node (lf 134705007206549) (lf 1044920334828765192) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 140754334580840) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 1008901984982138926) (lf 9002839860469435924516) (lf 3556941829)) (node (lf 4362543159) (lf 9298077842039919706156) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 85222083657748) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 8707691939896383438856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014031999119) (lf 639043) (lf 8707908129171172032550) (lf 105014031999119)) (node (lf 12819292335) (lf 7896161325630509187124) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1130531060825522212) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1107963581577822222) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 828744798566744086) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 963882480107700300) (lf 8560181070686570725444) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1135024762163740750) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929871) (lf 1130534361507938372) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552835717) (lf 774708756708950046) (lf 127550328799264) (lf 112711552835717)) (node (lf 101716973740197) (lf 8855355976573503766558) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 738675560435449868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 7969624018563054534664) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256632915856606773254) (lf 12080930868) (lf 1062939679261327396) (lf 10256632915856606773254)) (node (lf 1007679) (lf 123156845821996) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 828747553654112278) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 140746883858444) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 15033172003) (lf 1107986671322202160) (lf 1368227)) (node (lf 140750441922748) (lf 8265006136212335362102) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 137999850012710) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 8560036925811680657422) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 90163174998048) (lf 2617368583)) (node (lf 26941189349415) (lf 15033565280) (lf 9076843028238220197958) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 9298239994716249522262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1107994368239648838) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 1134996726899245086) (lf 1108016358136594464) (lf 87420906365067)) (node (lf 9002857884217955877012) (lf 123155906297886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346977364) (lf 1062934733606715404) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 135805122822326) (lf 140746615422984) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026205551422750854) (lf 963875879145439267) (lf 9076861023945032040484) (lf 7896026205551422750854)) (node (lf 1400987) (lf 7822338317239982850094) (lf 1400987) (lf 1400987)) (node (lf 53332287299617) (lf 107762541953056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 7231952416195958210572) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 86871082909726) (lf 1062968266563715120) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 918839882334961728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 107762541953072) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 9003083042754686468110) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 140747420860436) (lf 155659)) (node (lf 3288637449) (lf 95667175931950) (lf 7969876246530466807864) (lf 3288637449)) (node (lf 14564253833) (lf 117660629778496) (lf 14564253833) (lf 14564253833)) (node (lf 68726792478797) (lf 17181138992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1122439) (lf 3539325) (lf 108856349163552) (lf 1122439)) (node (lf 62125695688749) (lf 7527082316872943042590) (lf 9003056061838852423768) (lf 62125695688749)) (node (lf 64327135158293) (lf 85221278351368) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124990184) (lf 1130533263338471512) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 11543085091) (lf 1062939679261065252) (lf 1204243)) (node (lf 135801968320663) (lf 864785691690139692) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 1153012773199069192) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214764557) (lf 13691543628) (lf 1153022670817132582) (lf 2214764557)) (node (lf 16980091053) (lf 100067638165556) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1153049057351761932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3211609) (lf 6789140491931134230550) (lf 1597587)) (node (lf 15772000427) (lf 1135007171320184886) (lf 9002983986652628320312) (lf 15772000427)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 1130538758749208632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020005387) (lf 112163273441356) (lf 140749836845088) (lf 3020005387)) (node (lf 12282388627) (lf 7527136360068471586846) (lf 1153055660864077932) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1071941932593037320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 1130537662727225452) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147925139) (lf 11678277678) (lf 882795692287361060) (lf 12147925139)) (node (lf 466997) (lf 1008900880974069804) (lf 466997) (lf 466997)) (node (lf 6510321741) (lf 85222083919892) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 9003056017858387312648) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552459918) (lf 1008922875703066708) (lf 9003083055948826001446) (lf 999903581552459918)) (node (lf 35737953509409) (lf 116560312827956) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 6789140487533087719438) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 1107967979624464406) (lf 10000375941)) (node (lf 130303739125901) (lf 116557896908878) (lf 8560262135479863541828) (lf 130303739125901)) (node (lf 990904631520952460) (lf 16107044942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61029808201775) (lf 140750642700356) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 918828891648401546) (lf 819744752982736926) (lf 17180524576) (lf 918828891648401546)) (node (lf 103916265447589) (lf 963857187447881758) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 137998104920076) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 6051171642093026263048) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546515) (lf 864791194952532022) (lf 140748494864420) (lf 10671546515)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 85222218137622) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 7969732107153134878732) (lf 3416479) (lf 3416479))) (node (node (lf 3557138469) (lf 16107462768) (lf 1107993268392067120) (lf 3557138469)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 7969822180245194080270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 972867685371379744) (lf 4765048839)) (node (lf 61026049777679) (lf 6420241643651337650206) (lf 1044953867785797712) (lf 61026049777679)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 127553751547984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938927759) (lf 13087522846) (lf 6789149506826970382372) (lf 96217938927759)) (node (lf 65424767508519) (lf 783720898397323308) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 1130538755796418572) (lf 15101272279) (lf 15101272279)) (node (lf 7986815065) (lf 7231862342004387381256) (lf 7986815065) (lf 7986815065))) (node (node (lf 12416376969) (lf 1008913531800387648) (lf 1153056755543883812) (lf 12416376969)) (node (lf 1548349) (lf 963865983540903982) (lf 1548349) (lf 1548349)) (node (lf 12986944728738332016672) (lf 108859906113568) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 8707691942095406694412) (lf 3244303) (lf 3244303))) (node (node (lf 819750800901554310) (lf 1080950781652107294) (lf 1062977062656868400) (lf 819750800901554310)) (node (lf 14295801989) (lf 8855355995265201438784) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 10402529328) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 675621311187435540) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8707908119275567382548) (lf 1138821)) (node (lf 7046733833) (lf 11678122030) (lf 9076680890955053170744) (lf 7046733833)) (node (lf 15637979273) (lf 131954281152576) (lf 15637979273) (lf 15637979273)) (node (lf 68726792233005) (lf 891813891691561016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187977) (lf 89620802043934) (lf 130849266073632) (lf 1187977)) (node (lf 4362477613) (lf 8855247890182446678046) (lf 9076861052532334362712) (lf 4362477613)) (node (lf 51132995510293) (lf 882790748243132424) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 1130538760896692312) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 140748494602276) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1130534357884059662) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 972852292208689160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1279072875734892556) (lf 116561319460942) (lf 8560181054193896308774) (lf 1279072875734892556)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 828752501791981604) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9076897039547911536652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7969732112650693017622) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 954868683783176256) (lf 9003056044246666379320) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 131955086458956) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 107762542051396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167751181) (lf 123156242235488) (lf 1098986069003108384) (lf 5167751181)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1099009161364930670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408773) (lf 918833290969448500) (lf 7969885242734605287460) (lf 14295408773)) (node (lf 12953526455) (lf 7896161321232462676012) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 1062934734143586324) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 9076897037348888281096) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 53330676293663) (lf 14228414548) (lf 1153055656166457382) (lf 53330676293663)) (node (lf 11806208975238779502624) (lf 117659824472116) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315693637) (lf 137999849750566) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 7969732108252646506510) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 9002902903167637831702) (lf 13221666949)) (node (lf 130304812884109) (lf 138548129792078) (lf 9003056050843736145988) (lf 130304812884109)) (node (lf 1062970472097415308) (lf 117661971955796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090799) (lf 1130522267014070342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750411) (lf 918841536971112478) (lf 1108004263508508704) (lf 25840603750411)) (node (lf 134702591025301) (lf 7896161313535881281566) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1130511268005314572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282224791) (lf 12214362166) (lf 9002983975657512042532) (lf 12282224791)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1071941933532561430) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))) (node (node (lf 810742502000967812) (lf 16912449603) (lf 1107994367903711280) (lf 810742502000967812)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 9076626824669780443150) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 1098968476816801824) (lf 13355786375)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 1108004263508508752) (lf 96218744414351)) (node (lf 12396716473473078771788) (lf 108862054031430) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695729) (lf 130852286480464) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 711647915559436422) (lf 864785697394393132) (lf 7969741127546529169444) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 810742496161595436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 747682759824424974) (lf 15101272277) (lf 15101272277)) (node (lf 7852597305) (lf 8707601867903835865096) (lf 7852597305) (lf 7852597305))) (node (node (lf 14563844233) (lf 12885450816) (lf 972868784883105830) (lf 14563844233)) (node (lf 8389140541) (lf 116559910174766) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 118757658394656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 972854491232206860) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707295297670) (lf 810742500590780460) (lf 140753058463792) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 963875879145553984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 860261) (lf 127553751547952) (lf 860261) (lf 860261)) (node (lf 3211591) (lf 140747420729364) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 82466593570838) (lf 1138823)) (node (lf 7046897673) (lf 98965710815284) (lf 972878680488017976) (lf 7046897673)) (node (lf 127556637982856) (lf 1135019264605536332) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507057873101) (lf 1130522266074546232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9814001136676590682123) (lf 107213927612460) (lf 882806686598234144) (lf 9814001136676590682123)) (node (lf 11216124835161333678124) (lf 7527091324072197799966) (lf 9076897081329353392216) (lf 11216124835161333678124)) (node (lf 102762974726248130400632852) (lf 85221278613512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 7969822192339821985828) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 7822338316140471222316) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 1098953083654111240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960966121102950414) (lf 131948912164899) (lf 1098969576328790054) (lf 10551960966121102950414)) (node (lf 4228243487) (lf 7822338320538517733428) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 738668406630514702) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 9002749780780306956310) (lf 2483134469)) (node (lf 59926672416805) (lf 1135012668878323776) (lf 9076861034940148318264) (lf 59926672416805)) (node (lf 59928551661581) (lf 1135023662652096590) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 1130531062973005892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835723) (lf 1179683) (lf 1098987168514752544) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 918821190637289502) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 1130481581190922252) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 1130538762775740532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650327059) (lf 1008905283517022260) (lf 9002902910864219226148) (lf 30238650327059)) (node (lf 499755) (lf 9298122878036193493036) (lf 499755) (lf 499755)) (node (lf 1024093) (lf 140747421474836) (lf 1024093) (lf 1024093)) (node (lf 1157563658807279808) (lf 76971182915596) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 319523) (lf 14362632278) (lf 1044936275599491120) (lf 319523)) (node (lf 141300197728441) (lf 131953475846196) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 9002749776382260445198) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3162479) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 1062952877763674252) (lf 14228258900) (lf 972886377069412422) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 131955623329876) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 1130533262130511942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863667727) (lf 1008895937332641822) (lf 1108013059601661984) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 972862741059141644) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259798) (lf 828737101985218568) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429905047) (lf 105558351282211) (lf 8781695104366632828964) (lf 14429905047)) (node (lf 2056383) (lf 7896071250339426730030) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 91269867290656) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 76971183046668) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 810734804009386014) (lf 130849266335792) (lf 8412526040113556504708)) (node (lf 11953940565911115702338) (lf 123157516910646) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 140748629696550) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 9002983963562884136974) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 828753594659684384) (lf 11208417415)) (node (lf 131403384938639) (lf 8855211861385427648542) (lf 1108013059601662032) (lf 131403384938639)) (node (lf 5839167571) (lf 698136016694919176) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 138005084799056) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 9076545771971115532324) (lf 783713206178758790)) (node (lf 135802102669491) (lf 7084369473998944649260) (lf 135802102669491) (lf 135802102669491)) (node (lf 761939) (lf 828747553117241358) (lf 761939) (lf 761939)) (node (lf 1693418338862694456) (lf 747672308155727880) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118757323341960) (lf 112163272900684) (lf 1098969576328527910) (lf 118757323341960)) (node (lf 499757) (lf 8855446057362144362542) (lf 499757) (lf 499757)) (node (lf 140752589668568) (lf 129752774836256) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277079) (lf 8560262104693537964044) (lf 3277079) (lf 3277079))) (node (node (lf 7046750245) (lf 954857688666898476) (lf 1099009158747635760) (lf 7046750245)) (node (lf 15503909063) (lf 7896161332227578953792) (lf 15503909063) (lf 15503909063)) (node (lf 131957033582820) (lf 130852286480432) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342663) (lf 8560027921910960783380) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f7e10b821f20d14f767708edf042a3b629edc1c500a2075a368c3990aa64daa365c54109ea15e2321c6d10b2a1b2a31fc6430b2618fa9ecc5450e5a15f29ebc88b0f5721b43d553d58d621ad460253d38e6e15fa3d7c7e90f5d4f46114827483bf173c0ef53cf8c0a19729e6c69b0d910c0e2a2873685ff0c0c17f836c83ef0ea41d581f69fb70e9c1884fd19fb63f42913d3c91ed6489c7b64fe38b2619727e8cfcf1fa21bd47ea4fdb9fb61bec37b8fde9fb73f6c37c8fe2a797171c2258642a7934f247c186f71efd4f2637d86f91f15489e37a8f70a43f487c93e926f0df2488290fd22724ea1bdc90f52278df61bd491353c7814203e2066c0a101994f1638387388dcf1a6c36646e38dc6167437353c3a3ba477c33491da83a30d340e88882a5cf06249738528a78317c40fb53bf87464d122c0c3d50a82150c1f9457f8b0214342bf47cf90f21f3a9dec55d0af14eee05080caa773063406553b789061a929b1c0a101ed47d69b191f4a76b072411680309cfb1ba473e53b38bc2196a9d8c26914154ebe1d183c0a75b008c2d653ab8bbe0fee1e783faa48b491437b86f52461491692286fb253d4ea61e7806f07f94e9e154836ca4571bb4375922aa74b071c2f685aca74717b403a81f2a74309a4507539fa73e288c3578a20a73f1ac435a8a5ca73b22043ad47bb90e61eea9cdd38510254e663fa887f0eb14e5e010802701ed4e5670386e91c194e4e73f93918dd23a129c7c22b05014e3624d8889103f21e440f469f8b5a1c2434f85288f3b17842ff41d191221f420dec1bd0f3a0742442c39707651d3e442874f108615aa9c5c6d910ef222437f87518ea221da9c4c3770e214e1e1e683e287ef0f3c1fb538590fe1fd29c1d383270a42040fc9070a70b08441029064a707419c84981ff20f94e0628a8527089d1c4638287108e1f1c14387537f8e0a0df43885379a6f21a1c2e287190e6a4c2427a86c6a6f31a1c2e287190c7618e439b8735070e150c9bc8579049e146c28e80fd26124b4497e86c905920db29becd851aee1bbc6bd537b879a16cc1f153798e6e0e1c07e930925a24bf411586c905aa09629bbc6c30e4d4dd60d683ab01f9110e214852f0885034e0ac855f0361033e067801701a51e7e1d4879ea6d74dac2b553738a8e0fa42275371873e037c0d1527f872e49fa35fc6bf0d7216b29b7c3810c2e1c529b6c56d26d70edc9b4c84910961f920d6c189035921a629d861110d14d9e264882990521e429b2c56b092a0652394c54b0e510f2e0e2804b0b9a0b540ee43c987960d3c1e4474780261d1c3a2440581020f5c26785ef08094d76267935ca3eb47948df86f323e94d8e9b191bd0de247aa9b1c6fb0dde471a9b0c1c7060a07d29afc5e703e94d761878830a6b716fc2ff535985620db293fc377076d48a693f921f24421bbc914527fa6b249bc379927ea6b31bec3789276a6af0f540e28059006111262e3844907e54c8611582588eef22043bb485f90fe217a689cd171a2614a23f8c83f0fe120c634d86e48f2f04541b640ab831a02aa3c6c86310611b3e990878c8d3b17ac2f98282859b0b342e6869d0d9d1d5e3cb856d0eae21329aac02702cd4d2e9a5878c8ea71d4c3c953538c0a196a9a8c5f103e94d3e0e381f6a69b154429984650ada2026404934b912221029a4c131026e00c29a3c5a30d914d161158286a687151c25653418bde4cfe1eb8404a67b4c8c2b6533b87ae17cc2025339838e17cc0fb53378fde1da64398768a66b0e241e35333912220223bcc8630ef121664398858a6631a6c363532f8a86113a3e4c7570f914cb63838728a65722043f653298be607d2993c841104b2244412480d8f06210a3a9c75310194c9642187a7910e1e9a991d2cb10854c8644888829057212c41548298ea220a23cec7f1107e1e7298fc54b08a94c761c392f8905f1fb4440882ea6371f1443c8784a63305640c253178312063407b53158d620df438953138bf2073c88653118f8a21e4444530f84560a0a986c5910dc14c2e98586f50dee4292985d0a70df24342855d0ab21aa1bec86e53098b3a168c32d53078b22164c32d530587762232981c0ad0c1a4be2980c5e90dc121ae3a9886aa5bf0dfc96f52ffa5964bc297ec38707814bc61bd92f0a57f0ce495f52fb8392072c1b652f98456097a97bc707071e18dc39552f58bf21a02969c70525a54bce37586e921a14bc6382853f0d621c4a977c39525a94bb696b83b4a5d71f7c3c1c8870f054ba696b83b2a5cf046c0d647c3910e1f0a972c3d907b614a2971c4e108fe127a970c1210d4e12ba96fc53f0c261c5296ec2a925b708ac1c5836ca5b314fc0ca52d7a5961f7a96ac2a305f14b4e29f8712909f04e40c3479f8312055c0d6466390fe1e7a330c64b212d03f6330859b0cc503ee07d801f01f91f9e3ab87e68f731d5c3dc47438e86213c2c747b590da1ed2968c3a30e6d1ec644887b0a59f044c01841af831206ba966c481095d21a633f871510d24b2e4438884a5931f74963c8910f191e564258794a58b02b412f52c386a20c4a960c50108cd4afe1c283c08f130e2c12d4755868a09221ddc7550f110ee623785510ad90cf61dd833d07714af629983750372065295dc5530732068295cc2950c961a022b8c42d089915be2b884fd0add4ade30583670a51) (ReplayFast.packedGroup 6 0x1c8e3838722856b072c15a41d7838a075a0d5c189035506c60c481b0835306240d4472b8e0e1caa969c38325a54d4603f9350a7ef01fca02533981064ce297bc54b25ed4fae034806f1f554b76018859f03e5453613f80fc8b0b053c01842638b0a194a12ec25d06a6098a3bfc77f10c61dc2884c077267d09e6285834d04f220ea87ac04327d51f661d392dc84f3212c3ec41f580ea071c9d185ed04f209f40fa4ef180ea3ed20fac1f505f70bec1b640059de243d48848004a28717a49fb9300a23b17a436f5109840a4422778d11d000a3bc403a8fb5229a450c778817b22394d460e3830f26a1447688e800504364422a11c7470fed507e0e383070be207c28a1c6ef22853ed60e38fb4a83b126ca0bc843103b221c40e53eb879a16cc9f55411a5d60ec29afc3cf26bd20c62f8830710615006041933a87cb0f341f253ff871a0db29fdc3090dc54f0603f81c7061e4f02778cef122114f9e2e29410a28b071c8a2535f897a0ff2994c1c7060e4ca28a2c305265144d603e933ea0db1a6c2e594229f6b17c4a0b4ef19f6a3bc281ac69b1ffb17c436f4fb5843a00126d0c547095d215e44088568edb21fc3b6486190e6218250ec2410b6e10fca1747d1804e03fa087c8910fa20d32002c10f000a01dc7788083284d00160879145226a001403a90f500e23ed488482690bbe01cc81a906d0832003c8a14005a28a0014087458d87160b9a002c00521ea50947784005943a0174011807f00f63ed481a85e71de244d42c6942b206a3bc47da858d2286179c836810b000a0bac0f8826527fe003a002d0351f6a41b40ce8da1000a453418381f113c20eac0d4458da80205e47fe81110112163425b84c3229a0c1c3714a1d943a01d487a941d2239451e2de912f8c0a1a1431e477b85d6051a3a2c5db08c20fea2c6c75910fe1dec3b087db0ffe1d6c4408745079e0ff40a483f90b1a03640094a1da23a507c77844a78d361b82087c10f1de2451420884a68feb071c99444b5838e4d7a258c4b10a1e12d23b7c38704b1129e8a2810f1de2129c20c8417225e05bc8a1810f1de244d481a876f0bbe12f41e7806d07fa1fd443f882d02ea4fec7fe906d092606d4273476fa26a450c81a84bd00da45140878ef1079e43d40e385e703ea05d417583071ffa453408893e681c316fc344879c801f01a41e784bd033a0ff49f487f9001e21cc3b780e0894f447425385af0832105c8a1912f0b6e28748a3543787f6453e071914ba7c61fe250ec6f3229e45343458f4c894f44742539035143a50da8a4c5bf1e9b178c2ff4a1d8832450c0e385e7229207d226cc51f0a321342253d11d286e44d403684d9223a0f3c0e385e7082e07d40f9912f05d610648a184bd28663ff404b9143074e179c8369109075e44bc7a6832f0df21bcc8a5914d229e16fc34d84a70bfe1a2c8a38457087e28cc95f8a1ca87317fc2d682330cae0a1a26cd11d09b250de87a941d8402442226cd11d038e179c0fa84192286136481a9149861e507226cd1350832450c2f381c703e609940fa82eb223a025c25e806d079e1be48a5914f0b7e17fc333868b0d12451c8a485db0c060ff43fe87fb107e218c432877f0ca60534230819b09b150d61d0831106a20f029ffc5db27fd50ce021849302220f940a587eb286321fc3bd542f8c06186aa15c5ff2843170420e540f8222052a1f1c59f0b4200c2087d145021e509c2d781c70bce07d42ff82eb07c64534a0f911d26c240d4a10912f0b6e503c8a35421882610248a1800522690f8e2f383e2a827018c9fe47ed86160c341b6410f821e4512002c5dd0009043e08787ed0bce509a428c88110a2163a3f6c5bd28251b9e0e381f4821f509ca10942b0dce4534204912f228617948a381c703ea5074175911d26c240d425f810e8dcf1024897803b22861fb487a8061040e44749ce86e6a85b1d6c04447ed8bca0f8e0e3942d03e9043e02f83cd007602243ad8759110221fc3f6877b27e60f8c1f2814b229610fc2458493021e3d347fe804f05ae04eaa16c30728594e769ce8088a85b507c88e542b881a5082a14c7fd0ca620fc4325421a26a507c88e9421284f43d4a12c2032211508e25482d70d99001603183cf097a00141fe542180c60f3c0e385e726c207d481a82eb060e453418c84c3000b1fd43fd887f10c61d643bf8089000a052aa0fc21922115076379914ca8374b441b6541984d6194aa0bc30703e950563429352a827503c2ff53f5a7ea18e2a08c69b0e321b1aa07c68b229d1b9e1e6803b07ca4fcc24986e722960b5c7fe540d8f061e3aa05c23306d94e769ce87ec8e3700ec9f946e780760f949f9848b229616fc37344a7894e1c6c36354098d361b7aa03c6670bfd50162f39360a80300eca0054038bc21992a00c413225d4ffe8a48689229d4ff61e785dd09760ff29fdc17b02ea450c7fe84bd02224fa29fcc51908994fde2d18664a7eb168c36353f3879a16e424883e489b34d8c7da44d789ae145c26c53f189da4fbe24084d4a7db1a6c2e585aca7d7124c1f253e786324f9c0a553e9879e0ff40a493e785d21fea18cc5dd09860ff218bc31706b20c62066c047020203329f2c6c7055a190a9f1c8730edd0ba6431877e85cb0ba41a882e4a7c315042ad8578a653020c99453df82b2157c26a53dda7ba4f7c8388213214d)) (q (ReplayFast.packedGroup 6 0x19ec33c86731f723eec8208fbca0033eb42088ffb840a3ee27f6c6790ce63fb47fd9041033a41ca7fdd04120753fb683a819d2079221ea26930a90db16dc04c8041048202e499b938690331504365851709591766983879c80cf025c00280670bb2106420890f721e6117452884bd097640ac87f816f21de1be4a2f90fc8bb3019c002809721f2176422e80690bae0fec3fc88171032400480145d980ce43cca1e840f08165184878816f10d9019e002809700ce221c0bd816f02ea176420884170f321174a1287f927c651dc00294250ff2205c3fb932b08ba3fb23ccc0052066511489b910720d63fec896819d0926010ca2c913d208244ec21c83e1289a1e62820c5e128291e6623d83e1053a1fbc3cc81ba8bb3221c0ba816f012e001482085d928854106443817b2082442c1029150a083221c0b7886d292644cc1029104910f001404b88810832104420b93e908ba509482087f9102e221ca3c85672216080488f5479a0ce08048344887800a524452884790872199c44382010ce6448c50e9124910f221ca46910ea8ef442c837903704d251ce0ce80e4a08344141009118a0631bc437b8fbf9f7e3f027f6c005293211e43338a51097a518c7f685e3206217fa81fd03f2081518687c949721ed511ea239138a6f710e49bd500388ba025c8019443812e01a422e94250ff60ba4a21817702f6518481c943f1ffe448408882ed028d5186104946128b241a2a21d06f206e0674a2c543da1e6103c87b5005a00a103ca3c5005a26e102c898500182e205bca21486d800a13741ee841b00ee21b404b900120074194a1e945890db117ca39933f0dde17bc4365001812e13741ee841b200250fca2c9070a003400437a86ef20f251dc83b50018dea1bbc37d8067000a159c2fc8479102a204c995876d21ea40040ba92df224e50eca3680e504de4492800c0671fda400c802819d28da0394137900090db17ac8b445d9800a50943fc881707ea176422e886d10330014a4c881890db40e4a1f8fff097a0444436549989c62942a4bc6fb21dd525683886fb20d1524e002840b227241ac81986ef0dea06748a0913f28da44f404b9458a9234eac9cd8472a91f124c1f0548d8bc6522e2de85fea91312f452854878b5e1e72a42c81708f540fe81e946d207d520e2e383f2a903117c99f85eb22a951fe3ea8780a8fb17ac99f547b8a8212b2a3cc415225951de2f794089f7f51b47df54758a861132a39c45f267e17ac8af5471a73611d2a37c133023d4c2e020930aa8db1a6c88e546b8b720f9240cc5f908f11dce88584bf22291d263a480e288ef19e423b45d98bb2177c89c447781ca11dc3b98818a8d306a41d483ab03dd519e1d281a8a06317042df9031207e4fce02193f2a8cb130c8ac5463a06e12ec8205461a87650fc104943ca893512483547778eee1df2a2cc9e70352512c1d2945914a5517e2f19408a8bb287c1968a34a8b70abc08f5459837228d2440c881224243bc1029102a8af160c9c34749a7c61d22a2ac4ad28a7147c22754518a3215e2a27c4bd097e4502a26c8170fdd512e2ae81aaa89341bc25e901ca88f1bec88d5445a26e159c8355443a23e454410490f6a27b117c22e913ca5bf4b7c89486ef2241510621780aa9b3f36746cf8528a87f40e40ce9070a87b40ac0ce9064a87740bc0ce9068a85710ec9c353eda70e160c1fd53e9a1e6446c1009106a6df199c9b75379a6a64eaa9bbc5d707f54dbe40b8478a6cb175c33d83fb26a74e6c23c53158cf619cc8af530b88764dea96fc6f325bd4bbe33d867922b9221e443910aa5bf1bec8b152b7a6124472915c733079142ae2ae81ae943b17849a9489188ba116c7de488789764452440c881221a080487c48818412086c876487f8bda07ca43cc779002521ce299936490db01b49f446d1836e1b42434c70510d1218e302937890a71c2c95b484ba61642aa424c66d143920fe1ea93ec86330f3c18c483d8dd248aa41dc70526dd20e63839376888711ac22147178e0a1c5a1efc3cd07bd0f861e683e087cf0f341f34837863e4bba0f3c1bf03cd0ff61e783fc906b1c1496f47e98e0a4c52389c7050e250fe61e783f88e2b1c1438a478b8fd21e2a3e9c84b0fa520864258848901f212c41048059096203a3edc84b10091d363ed874c8f7b1f6c3de47738fb61dca3b0c7db0ec11ff641f87fc8ed720fc3b5480390da200a3d1c86d0f451f1643c87c48f4321e43d047bf910e1efa3a5c8870e95200644388008fab22443ea409f9122027a3e5c8910f951e6e431879a902f21cc40b479990e61e623b3c8810ecd0a9e43f82a68e8321fc3a0458f90a6163a285c83d0a151f5e41c850a8fab20d428547d39076142a3dfc8370a150d363ea834c8ec71f5c1a6474b8fa60d32153c7bf054d027e3b1809e80271d2c00947498e92004a3a0c74100251d363a68012a84f168c31d54258bbe01bc22e83fa8e8b01a43a253e189d24f820fbc1c703ed077e0e281dea747071c9d153b78e124eda9d5c06f2755034e0c480d28e531c1c39453718ab24dc2a02c3a325f911261ea8448823f062c08f46a58e121a9211bc1c9046d07ce0e381f283e3071c0f8443387b210ca95dc1b7257507760e281dc83b307140ec41db838a076a0f7c1c703dd0fce1ea83f28c171c2c30547278e0e1c9a392c7070e49) (q (ReplayFast.packedGroup 6 0x406408f8493090a296a3bdc0710ee24aac1d78f93008e418494b8eb31d6201b425e85db07fa1fdc9958457254a105c44c925b22ce16ec0229387086a4eea1d7c3af1fca01c405691fb0ef649a4205841124b64a9494284510cf610ec524868f040a1dc48d6477ba52e41841fa84bd09ae1dec22b92a48ef702b420b925b250a114421d8a4688af47ec10d821108ad0ebe3bd83af1f393ece20892a4875f03548fd808f02ea4394a3481a9247e0ebc8d683ab074a4ec23bdd061012a023c7d79019022200f43bd4fafa3f63acc7588175247e083410d820122ce3e7e952889923591dee04780990ef63e7680c818f21c922662f385c3112b1b9c0f981dd0fb2076a3bdc06523f605d4872923f033a225444c821b04021d1c95291ad0efa179c3bd86e69f37173c0ee4a63870e0f04530c35b04bd294e2e781da9473044404c803d079e508c0334a018096075a448d33b235921fe09e84dd07ea117425e84d714a1218e94b81ff0412115e8b3923f07961bd4956445188a2144422b483f8086523a3cdc6310d1d1e6613f85ed269d1dc613f887e8c0f518c25e946480cf01b49af400f812e003c7de8fb31f3e181c0338fb7083205ec27d8fb91f5e40c4002889114a606d4a2c4067801e181c7ce8f9f012e3ef47d9806700ea001426e8567097a294453088910afe17b40f986e71f5a09f417587711f721a245318299053a280451c83870eff0cdc1e04771897a01b42eb821b07fa3ebc3fd817505d2503c7cd4607801e019c0b8816f26a23edc7d786f31f81093e127860720651b5e020843b0c0119562b587bf1085180623a881510264cac9c293ec88ef01a43a2826d229d06ee33d866f222105de15482de829b17c40f940e5846616b2007c06700ea00143cc83f508ba01a40078ef101ca41e42ee83fb0ff60ba40a684190bce4fdc3739449203a0baca0781751fe105367dd817b20dd0396033800f1de21e64034800508ba01d40a684190bce4fdc0f98265200a03943fc83fb07f21b5ca3184bd22b1039603a85e703e609949fb93e3102e05dc07285671fda11e20a6c00f02f60014007879900d21174033814d22a2442c2eb83fb0ff24f8c0bb826504da4e8c8aa4177a00205bc81b414d800a019c0078ef10f3201a422e85671f7e458c25d809714a1003e3cc800508ba0fd40338075038e003c834814d0832179c83781f30dce1be437983a720ee41e42df869b26a250e4a24899c829b41a483886f10dee41e481a9076801f00143cc845d00ce01d400784190bce105c0f986e704ca0e9c17586010da64d44a3481770c8a41040a69131221640dc8a99001087219e43b6881308e90536034845d0ace05348819119224650ec21c8476829b01a437c903f033a12f4800877f029905de132800508ba0a1c1a983c102ee447c8859037075e0674558417788ba159c0dd81770b7a1fe49b785fe8c03019c3cc800f0832105c2f3800500d2117430090410caa44c48ac910b22a6177421c867928e20fea32ad0410ace195489491032232448c9fe84390cf252143fc46558df21bcc8b5916f0b7e1a242ff460180ce1e64007841900ea179c37381f3074e0994002806908ba0a1c1a983c10c02455488585db0ce61d143fc88610ca918062b386012252440c89293fd0ce64d4a300c6f3222a0ebc04b8a34837711742b381770ff24f8c40b900108f240f4335903a82ef01a43a283f9097a40f2007c0050f3201a422e806700ea003c0dd9121221a18048b185f126a207cc3739039287e099417580e50ee20ba40a3811102ee3ffa300c415226600143cc806908ba177437683fb22c245943fc88170c02218c977915d087211d2300c0050f32117403485dd07f61fe4430915f262a18020ddc06700ea1e640078415000a01a422e85d707f61fe440b883f037619ec10d84752252446489584390dd2448c89388630f3520fe22e80690bae0fec3fc93e30be24d440f9826501ca4004a1d821b20591e6e22e80690bae0fec3fc8861037619ec10d91250c0309b432a41bba2061bc488a400f800a117430092df0ace17c49a881f304ca003c890910d075e06ea007c5d70df6003c817460180d2001422e83f5038e106c88f915122161bc437b85d70cf645648ab83fb0be220fca3687f90c024554430879a9f7f4d947df500580d24454816900122960c623cdc26d0ca506ee81c943f200206ec3cd87708e3b1c743214ffb89520fca7d8c59b0c711e660338fb10f3240147fd83dd0bea40ac20d817b22361bc437b9141206a44fa819c0a3046d40ae002867b00ce01d420785f3290241bc815911f228a3bc481b87f503e6456418082650dd240048ab915b0eda204c23a84350872454c43185c50e320a1c119822b0c8140ae37886f722b250248ab479980ce40ac7de9139082e137404b87990df21bcc89f945f22811e6688d93f702ea1e62815c0670bea3ef4a2386ef1de24502801d44f2065400603294729ff73fec89c8419226d3fee207841122a13eee7dd90709f63019c03a8fb09f7f1bec37791031de244527dec06700ea4cea7ddd4950dde3bc483c4fb1a676441a033c0671f563ec47db8fad08323fea7d8c00500ce3eac7d690011f663ef42ef93eb1f3e159c9bc88911f7e3ee420b8fb120823eec21c85b708f62054409932b270a0f7c27083fc9f7f1bbc37a8fbe9f7b) (ReplayFast.packedGroup 6 0xea40b181a8aa1b18b422a550b901a15b2a84d34b0add541e2fd950587fe106aa81c51f0a321352a80c1a329ff4d2c2b554fd8aa62af2a66c1b513c54f9629d915129994c469f282de858b3bdc8ae820b21f50a2698882c4850b0a241ad8284907714bc9cc883aa95f0a64a5754fb8c5a1132a7cc47f0fa953de0ae8184a8570cb4a1554dba5964ab2388c6b10702184c388888911161f143d594daa9eb156c2788578a9e70a8ca4054dd8a8a5372a78c5f103e153be29887e88f331e6408554ed8912047aa75c389265953a603d81eea9cf0a3c1148615016e0922a5fd4bf1111539639a83c8a9c70de40e7832f058953862e481daa2c709d48b18466a84b0484a1254df87464afaa6ec73126594c4e29d87148f9f0a6498947b790ee4b4a3cac0df29011d8e3ca8274869b17240ec42f5873a0d343b187cf0f6a0bd23cac7950f6d0ae615c8198a35b15048d64505888a14142b454db8532073c12383490581536615183230581535e29684e50ad153560ec85cd0b921caaa69c2c3021e1f02a68c229051e0922a67c1cf0581533630b853b0e2d532e29d883aa9930d0c16054c788521112a62c4e10d5e1bfaa61c47f09c21322a60c7c910f952fe40f849ea97b07a47ed54bb8c5652e631085aca96f0cac442477f87421dfaa5ac8750e0152ce44792aca963208443d54af8bf21a0a9d1c38f274552b62a18578a9530304a5454ab86560a741d954a9817600c2a53c0c50c6e4fcaa52c51908a510de3ea881f086e126aa51d2c7034952863e9888ca93f4ba4389549d8f92208aa4dc2a329331adca215497a5ae1c52a4ac4af0a3e114aa49c0c50219523e2148440a91b17e43805485827a05faa21c37d288552061ce8557028a1b640d282f90f231f3c3c853a38a8a4e8aa3cc07b050d51de42887f6a57311b495c5473890a047aa35c1fd22f151a60f480ed0501519641187c90589518e3c58822a8c31c0c1d9944f8fce21f29d1c72d27455126396857ea88f4b2c38942f585ea0674138544584b217240ee544385861f144448712a87f0e0c29f860d0e2950f61c392a4a8771204269542b8d6a1bfaa12c6a705c5508e0f182f6a62b14fc98a540f8ab613c42bd53ff8852119a9f9d45108a54fb609c82e2a7d317e437e53b180f600c2133c26705ed4e8e317932ca73322344108568a6f318c49b7c0c504bd4d9629b87e8a6c30b5c321535f8aba1e7a9a9c389254948fe1d5923ea66f138c2b7531585464bbe1be86b702560b0c3e387c5077622240cc871725bf02b4306825ea59f02b40cc52b18a6e1abc38952ad8d5e4b4a955c81f09354a961d183c6a52f0e8c14352858a2e12aa934c2a3021d46b62ad91ac8a6b0de429a80b724b704ac0cc523f81de42aa8fdc4f70a8215ea8d6c4e90af545be0778286a2cf179c0f851638f7220428afc8030f0d456e2e681d8a2b322248abc7510e0545562198528a2a3222c4018444a29f09641178638a297168c31c514180aa075a89ecf6f1f021be47c8513b816e29fa898c5c303b144a659880b71839447e1d083370789446e2e191198096076a879c04f0275439603c92cea0eb1b3436382a927fd41be08a82b48f3301ec3cc506b814204323e8c0790fa2059a830d357083d40fe13a87b50ec540ae24c946a8ee301ec3b84fc1821e1e941244f338ec202223a2c05520010ebe7e092a520560ebc79991fb0e8a40fc1079166a07f170c3ce503d802a077281dc1f30fb21b9a81cc07f26c140de02a85cd05ba077281ac4f3084940ce41384c4a063173c02c83f2a05f0e8495f502ba3f61d1481592a50d124ac2815c3af043a3cca80ec7df0769406602c8898a00b052c25b933ea003170c7ffc2d303b93fc62dd93869f2716eca154eb1885a182a41fc2a906291d1695583af1e661d1441f8f9300a23ac241fcfc1254a00cc1d78f3323f6080c10c820f235a48fc8b393f700b20154830925b2032017c044875b26564a141d78f331f7e49a4942840d087620fc94b4fed80fe22627e0c3af1f823cca7f2c5f303e53f0610e91fa9f7f176c031803508b63ace7de83fa8e8b0ebc79987451d63459c10791fa8e8b0ebc7998eb1247e1d148d6820323f53ac61d78f33043247ea3a2d2ab23f60ebc7998eb31d62087495285c31132077402e808300f60b4c9348fe5203200dc3a28fbda7320222128c2cf04a10ebe1d78fbd02f648fa3b2c7410eca02e27dec3af08324a9410d91fa9f7717340ee4fb785520e9c18a4fb389563ebe28684d49f3f16440ed4f9d87164be252dc0c508a1291e09c92cc9123054c08f487f809601d444c48638b86076a3bdc45d26c90ebe04b83ae88af145c2bc43af875e01cc8fd8eb31d62115c8b3804b02de48fc10d82011f3d115e10881f9041a4a948d693f7247d0ebe3bd9269075e3eca128c25103ad0ebe3bd926900ee0ebc25b886311210ebe1d7886323590ebe3bd926900ee418422b8fe500ca0ebc7c98047252e102c92d83cd0b661fd417594331f5e40623bdc457252e41847f2887f2509115e830929723f61dec8d6806b148e49a425e85df07fa1fdc9958201247e05d480c81f908ae459c95283cb082e4ab49f9925a948f47ec208820525491dee03883af1f26011c050929723f6071c3b892ab0ef649a41eb840b082217cc3fa803124b64a9434781f3074e0abc338831502ea)))) (q (q (ReplayFast.packedGroup 6 0x23cc3de82431b22015434b47bd8a2a149c1ee845507ce33346fd843f0b6e23cc019835506ce097c424804b00aa323c42e8de3043e37dc9c387f30ec21ef42068deb00c602223decd2707ba145429187bd1be5217647c8d2707ba0b5442e8af491f3349c1ee85150a46381425988f890930f741f38ccd1bf623cc0198849191e016c66f8c8f1b22084c6f14cdf887e16dc0b58d4500be33069ce93869093012434bcd27031e35820dec3dd10ba06f49c343e791e60d541b3825f0a4e14541f38ce71092115472086971956012ca9680931ce62c7e21d89fa8d2f0f9c1aa836704be23cc00d801d0d2e21b610e8e988d2f083c6d485c30a4e0d9c1ae82030432374471285e703e61a5c2d6860b0ee250e2424c04d195601641078da887cf23cc1aa836704be149c28a83e710920904436804d08aa024c71b89fa94ef026405c486d91e60f9c1aa836704be2124120835506ce097c293851508a6327c21e8a769093149c28a8c7b009a012c02484552a5a331c1088ce31c6e10646608cd50a2a148c66f87bd895a124c58f43e790920f9c63a821d19c6178467188f3003600741aa836704be0d74101820f0432332466387bd03e6170c4364c75831a062407f827f04063322424c84918ea10f410e8e6e98eb149c28a84530482021c1aa836704be29de08689fa9093083c424485d8a2a148c0958b1f09f212b2424c849010e54cc12088f306aa0d9c12f852703161454291818d26ae01542e1845504322174a9584b3040636f46918dd9087e23e624c8b1e90bb080c6dc484984320f9c2f0824111e6006c00e835506ce097c1ae877103e621742e1884910db168ca1c485d8ee2021c429c35506ce097c293851508a6041c002843d13f521263b8801d031606349ab85c3274a1a5c67f8e130ed710fc436469786c6148c7da885c87cf23cc00d801d06aa0d9c12f85270a3a0d7428a83630a46214caa3828307ce083c10e82190f7a1a5c6d58e9d0ed638a23dec3630a46331c6718cd10ed7170c2f38fb514ed1a5e28a852711e61474291885306ce0d74aa3828307ce083c10e82190ed61154019801b003a0d5412f86970f7a38dc28e85232a82384c71991451f6a4cec20684d48f7b369402a8d33031e35ea34bc6972a8638f234bc5db079e090430185e70f7a365c70985c30b6e212421f85ad10aa23e434b87428f7b179c1b1852327ee3ed43de85c314ef16b442ed52b0d491ef628e83f50a46136c6cd8d411b5e10fc2618b208ed701646638da5081236747df800487cf0d9c1ae95470506147429188f306aa097caa6955118f609041f383dd2a9208441068ca719264fdc7da8c85196a10242098c9b09a6327c261845b16590f9eaa88c7b048231d41aa836704be23cc1ae9547050e553433680330a4e14540c48455192e16dc424843f10b6217453b876b0fe21ef41f3853901aa099405c829f163a02741cc8375036615640d1878f0f061efc2468194aaa323cc049818d03120d9c1ae954701ee0a1aaa6cce9195e0124aa68d3aaa93552402c804d1911552664b804b1b35551eaa395492aa2554aaaac5532a01554e6449533043a07cc2f38da4aaa35524aa39533041e08440f985e7194d5526aa39549198e08440fc8ce32a963322aa4c5150a4e23cc026845506aa0d9c12f95472a5a0134aa895491b355546026821103f22ca421f8e3d2a9636f2689c0ff1a25553e21f9386aa9b063c6c0554b8bce07caaa3c5150a4e06340c5935708aa23cc025835506ce097caa38c7b040633240f985e7043a338aaa3c2412a8e552621f8b28aa8f325c1018dbd03e6179caa2c21d1c79550e21f95418b6e54fe424885b0fe24e1a96ec1c725b954b6a9e952d19cd54f611e82411b5154eea9d826d04d23752a9dc5270a3a14542918cf704d6344aa9cc18d031203fa479c35506ce097c293851511e637ec666953908a6364412188fb087a37baa9cc35506ce097ca9bc18b031a54daa97ccc903f20814663886319c523cea97835506ce097c0c5818d11e608fc1209537198d23cea97835506ce097c293851511e6115471b88faaa6f076c0e28597006123f61cc83b491f7062c0c688fb11fa00c271bce37087a10e466a4e3799b610fc71b48f386aa0d9c12f88f3031606349ab9535aa62105ca99d53303f2083c64555339b1a080c6445531aa6208441028d8caa6336940fc8dccaa5f0d541b3825f11e6062c0c68dd12a5e00c40e29530aa5f0d541b3825f11e63744a97953183f236a2a97c59703b523ce293818b0a2a06340e3803107aa165c22a88f319ce54bc0ed8da8aa5f0f54720823d11fa10ec73948f38a2a149c1ea845511e6145429383d508aa08fc47e952f19aa10e466d552f87aa54ba479c59707aa23cc12088fd2a5f10fc21e8e3691e7076c66348f18316063447988f1006154b611f8cc6907315241c68838aa570b540ec4629816e065a30fc61f0c5216b2a94c3db07ae134a313c46b0a5e02dc0cb915f0c4d549e2989525a5da1c52304c70b0c1214a2a91c1c9038e0a02a83c62d0a96120427583e92a0e12ac2b886beaa43120427584acaa3f08c4143551d87aa0f6422646278a5e531a30ec6270c3a16b2a8dc6bb0d8216b2a8cc3a90abe05940d655178b3a16443665515884a10742f2933eaa270ea40ab81a8aa23157c0ac81aaaa1f157c0ac81ac82c7) (q (ReplayFast.packedGroup 6 0x2cac1078b2f09ca368a05cc09b086a0c24693809d03220f9c1b3818b06aa063463d8c9b0876325c9ab82591912451c11e8caf0ce6116c6918b3081370f9c1848d27013a06440c5818d013631ec2468c8926ae325c82082628017010423a86d7102a002c3b380b884c7326c020818d031232bc339845b0bb611dc2c18c7f102a204c07f932b10be09941319386891b0c2404d8c7b013a326c693819107ce0d9c1aa851d0a46073411e8259041a54cc64993f71f6a321426d8cb509864104596845b195d026e18483e71a4e02740c885bd0316063404d8cd900c6080c1078cc9198e4d5c9a3938119aa199c34286010633116c674427988ba31d465e409b8612083c01a83091a4e02740c885270a3a1454291809b1b3e018c10c8fbd0631026e246830907ce349c04e81910b7a09e40c6818b26ae38cc63b8035040608646e08e170bce07cc37393f70e8a4d1c13282eb1a9634ac333809a84f300d40318fbd04f1125e72284971a0509e624683091a4e02740c883e7043209e224bc7711b7909e6031818d03164d5c01a84970b0e09e43dd93ab07f6515c6de47bb88b61174820852706ce14741ae85150a4606340c482831a2509e6031818d03164d5c01a85bd0bce07cc37393f7268e099417586670d0a162436b845b04f2355c63c809a8b133efc722458780c64e7224bc063031a062c9ab80351c26080c6dc84972859160e339845b08e9125e9958767270e29dc2c18cff07f61dc422d8e28891b00d418483e71a4e02740c885bd0a4e062c28a818d047208f4246875b0eb21d749959385102e125c18c9357089e451c0c6818b26ae54dc02a85870ce611d422d8e171c6634aca95902b1cc5161e72282791c5240aca958eb68633149c28e85150a46367c6cb80632a664fdc7da8d41063236ba24bc219061112361848d27013a064414f806300c2017c6e08d4b27ee0a9e10c8e16853f00d404442799b5638a43a28d3a8323329c0c5818d041e41846d24147841e369204ec3091a4e38c4653818d03160f5c5b381c7006200cc2f9820f1b4a0154699809d1aa2051c17587f4828f017c08880890eb250c4802409da28a388204dc05f022202243ad87590eba4cac3b394310f764e1c1f080b90296051c14f85870b12125c246812b013a026c0c8855707320a9c13c4e3196ce147429184091c6245142068fb509aa5452718c30907ce4ff4a03868b043238c2668c21919a1501e5b385f3280d50e610c8e28a80f522c1f353fd87ce16f45b385f31b9317fc691c68b19712d9e6918c8b193e31ec9fe83e70612149c1b3818b06ba1454291818d040254cc64993570e8a10342278c97190612b4651843b092641041418caf04d62d9a691d3fd0612149c0c585150a46063410182192a6633246e28db926ae1d14206844f1b7a12b46918dc90876124c0868a44a7fb349c1848ca704063732710c2191c414e0601a803b19a94d1e2f385fea6774d1c31d4039807200d46634df3816e27d2693c309043a37cc65783090ce2349c64b8c7b193e4c2c21d87ef102e11d422f8c7f021a4c5a23bc09908c211da6f9c30907ce181465c8687040a322c2f6865a9a4f0c240c5818d26ae25b61088c888f7b18149d24309861237dc3de896d0df6378a4b6cccd1ac225b40ba818f1a4d25b618487bd1be613740c5818d12da38de1ea83d7084125b6018830912da37da6f9c7bd061237dc71b8db51f6a37ca71bc1ff041636440258c8e9be71bbc7044cdf860e1b823dec3091bee37cc3de8e371bd64cec647804b1b22085466f533b8066087c10580631bc636d47da8e0902e63514897cfbd063138de3de8033061237dc666912f1c6e323a897c40f1be538de0c5818d042e087c6c88de326ae2bec6f38def273a4c2a66fc17b1bc52d960e9825895f7018c030805f1bd636d48a28d448f7b0c246fb818b031a1ef4018896d838a071c479cd9103fe36d23decdef061237dc66685270a2a06241ea8de7089e10ec46b85f926161fbc40b843b1ac206d423d4309999a0f9c293818b0a2a06343de830900620f546f38def089e10ec4798df30832043445748f387aa379c2d285bd0a2a148c26e8e0f0d1618e438c8e05095612444c14309861237cc66685270a2a37bc2098de7089e10ec4c7430991e6323c18484111bd5237e46f81b312d90c264798c8f199a07146c8803f06121fac20b8de71f2637ba184c1c71b6a01bc2ef81c51b22062c0c4938500ce4ff41fe8d451c1212dc0b3830903f6378a479c1c51b22071c0fe8db487c7062c0c683e2909309bc6da47bd87ce1ef42de86978d2e17fa3dec8f310921ef447cc5e5083923ce4248c8f0f7a379c66683e706ce0d746f79381087610346f5806311e617842f3885d1bfe36d41418cfb08b609bc5b248f38b7a23cc8208dfe91e7116ca0386d690bb0d9c1ae818d031217842f3828301fd21263de8849083237ca424cde70092349c66685150a46137424984ad1bde4e0421d809314891ef61f38ccd06ce0d5402c8259009a323c2de83eb081237bc6f58fbf225e37fa34bc68b1c1d0f9e1b3835504be23cc1f38dfb199a1a5c6f38059009a364464787bd042e104c6fb47bd809a323c02b8d271be601646c882430a3a148c10b821303fa0fbc6fb8de31b6a3ed49fb85e71c1213546a286e7097e2cdc095833515f51a5e1f38ccd1bf6) (ReplayFast.packedGroup 6 0x358410e8d7a920306241b3835d00ea0a044808905124306e40d989ec920b35846bd82051abd24060c489e3141628ec51a81b501be33ca47dc685007201ec03883091137226c6da821d1b99226e101820b1bed214e01c80150406083c10e8da51b9a338c74c8a5300f655143b58d0c892f0c2401c8015041e125c4318cc71b5201ec429485d843236e2184c039002a323c1848c7f00f6226c1aa836710ba097c24b485d913600e41848c7f00fa01ec03c85bd1916323c1b3835d208232bc141826b10ba178c6e4489b80720c2463f807b10f3322c6478205194d21766428c8b193614741ae83630a4632d418d84db09860bcc5aa458990f204b224bc8632a650c6622f8a0e861300e41848c9b010232146478083191609a41ae80d506ce0a0418c430980720c2403f8c8501aa062464f810708ba279c0ce8c86863303540c48103190e06744ee43098612328c1fa80d50072021463d8c87031e05b4641430981aa31ec6478039002a040c643830900fe322ca9982050402063c6538c932002320a184c4dd07ea14742918189190a134c0ce84bd13d509e60c4889b036622aa0dec18913f206cc4ed409ba99a28ea01cc3e704f206f401c90411cdd00e601c809b037a0c2418c821b1c363ed41e58e7d1d010c660de8589061106f647d81bd013609e42f681f304ca0c643228039038e02e40f0885d1c66125c2eb806901321174a1b485d831a062c04d81c710ba00c413c87710632149c28a80390172113c21d8109115d217647d8309037a19ec1f3809b0072071c05c827920821dc418c804b10ba10ec98587ef102e11d41088cf508ba367247dc309037a026c01c81c70632062c0c683d70062012c02482111a42063c6ae485d809624020dec3e70136149c28a8039038e02e4227827920821dc4184831906ce062c1aa818d1c7a10ec020885d07ae00c4025804904b23694699823d0b7606f242ecd0d0316063472c845d12fe290c0498030863309e41f383192082338a18cc309013609e43b88cbd0072071c0c5818d0632012c01883d719b2117408488b0863308446634279943a00e404d81c70612062c0c682791cde0c641eb8031009616261088004863309e473b803919b60c240c681891ca611dc4918d0884f30c2401c809b143a09e40e380b907ce062c0c681890b12172402581dd07c600c437383d7205e217447d843b0632221c66248fb87ae062447d8d67110f23640d9896090bb0f5c2938515089e062446b895d03660a7442e4589861200e404d8a1d04f2149c28a81c70172113c1f3836706aa09642c488871242240671e82111b3523ee719845b1c8916260c5818d006223ec2cb85a50c8218f4480869308d61cb448242798472160c13c8aee8b07012ca9b4279838e1474291858304f217cc443823d1b4a086c6cb91451f6a4cfc20784d48b0702e42c48583110f331c1088ce28b0708f421d8da51b56221c2c14aef99b608f400245898b12335250ec36706ba026c2f3803903e6098c1434923812e03da42ecd71198a35b46c08d670f77116c005c43b0015197e34585fe8b0f35741068d6484f3149c28e85150a46336411e8d9e8173062c0c683d5009a00c204dc309013602e401c85270a3a14542919531082237040fc8d9e813702e4184809b199207e4663409b86ba0d9c13c82810a4e161c1aa80b904b2026c01c83090a2a54d4227865f08761eec42e823d1243024c58f485d9b1a4fac67a85df08ba026413494368f77062c0c6803111f625f411e845d19e9197e6cd8d031b7a08f422e826915dd161e2c3835506ce02e412c83e70a4e14541ea844f06120d74a9c865f0505162611e8d9a8b0f0d541b380b904b20f9c293851507aa113c04d830906ba0a042c385892a76197e8a395308173026c01c830907ce149c1b3818b06ba14540c681c526ae012c22783e3006202e413c82810b0e1624a9d93cf0cce1a1432f8cf71b7a1d9e22e80690dad197e13482051a1916264908923087611746814587999232f4246c45d04d2248a13cc03904c7025c98b4191812e22ba05cc3d700720d541ae818919b238cc21d88d71ada063c0d98d2b12ba05d41e0409d838a012c018409b9b8a336c184820503f2080473780051c361d14697818f1ae100e6184836706ba06340c4809d0136394c05c8e7700720a0c6e280ff04d6041c6848461141d00e604d8c9f013a394c01c83091a4e064403182191c364fdc7da8d4f225e3a0205cc09b193e0f9c1848d27013a06442de868504064d1c6e2409b817200e404d83091a4e02740c883e704c612342c3843b19b209e418c45879c66116c22e8e451a06181434285e10cbe09fc1018dbc891b026c05c803904c60c2421a8d27013a06441f3852706ce062c1aa851d0a2a148c0c6935704b2451c246820f1b3d123622d848c86330c6466c40398316063401c93572701098e05c809d04c6336418483e71a4e06442c385d30bb65054674458780c63aca131c3091a4e02740c8809b0876098c2c380b91c660f9c3b386850b111d9e1f383091a4e02740c885bd14aa041c42e85fe8b0f0f9c18486670ce62874722426381720c2404d84351a4e02740c883e706ce062c1aa818d26ae09648a38263225219cc246c20f1b55098e345818d03164d5c131823d1b65098e0c6818b26ae0f5428e851511fe00c420983ef0aee))) (q (ReplayFast.packedGroup 6 0x16f40ee802501360c241ae83630b060c5432f85ff0d162c7a32fc36706ba01ec0f89041050d160e0e285bd06c6148c16a86a5297217fa13cc05104f1123604d81bd0bce123424b8cb8891b026c0de848d0bce36cc24bc5bd0cbd12362f385bd041e1a5a131c36706ba507ca3c8fb4837b54cc6da8d9103fa323a04ec15f0301026e131809d06ce0d740c4848d013601c403a8281011606f46a38de319fe36e40ce826913b906f604d808b013a0d8c1ae848d00ea0c44038826306aa0f040de8497031206744f1832513c1125e67b820119f509e62e4825503b5026e01c80470b06098c1ae809d06aa0f040c5818d04f200c40e384970832026a13cc26306ba02741aa83c1012e09e22c3c1b3036a25ba246c26306ba02741aa83c102e2026a1f1c8d30372238204dc51d0a2a025c2bc809a84c7098c6af8075013a358401c85830b0d098e04e8d65040235820decd430402351204ec08f013a06f40e38fb502f6062c0c68097012a0f8c01886e7066e09e49be41bd86ce0d740c485bd0bce1b9c0f983370bfe41040de809726c60a1a04ec2630822023c13183d7013a125a131c08f04c6023c2468097012a0f8c2de818d10da00e2246c08f02de05ec04b851d0a46134c0c5818d08364d5c007848d1a8607fc6a8488789322db22c1c2550b05123647f8189110e23cc480895d091a3702480cd0d03fe33da47fc51d0a4e14542918189000a367c67a895d1ab923ce6af81ff1af5221e6e281ff1cdd21b62ff93b90c620322429c4c316dd125ea9888f31bed123672c81ff1b3902e605c8e7287cf0d9c1aa818d0196033c028825a817302e424b83e71b5237ec20b82111d3102e642983e70172339c1b3835504b6042c246449787ce36a405c8ce70a4e14542268dfb092e0d9c1aa818d008e096c06848539bf60f9c6d480b919ce0d9c1aa825b091a040424bc20f195512362938515031a033c064805308990f9e05c8ce70a4e062c28a818d00a20f9c6e8849726ae11349dc8dfb091a0404436448d8172339c0c680510316125c6fd81c500620f5c72e83e71ba20d9c1ae8d110502123224bc4971aaa221c6fd4497892e39741f38dd106ce0d7409e88ff1a2211746fd828110a64e8247fcdfb00e232ac1f382031ba1221e1f38dd100e621b61018caa90a703540468084892f01dc655890107cf02e4673805107ce01ec03a808300fe34446558e5d08ba37ec24b85c303ba214c43682191c4921b66aa8e5d0a3a1454291874505aa104c69b8ead095e3a3426984bd092a30ea429c0b919ce149c0288515089a042c9dc449790da32aa1f3c3e7031a062c0e280b919ce014401883d703123974688845d11b2165c1f181dd0dce35fc0d9902f12c10f9e05c8ce7031a01440c581c500620f5c72e859707c606246bf877103ba3aa4373845b205e221a05cc0ad0172344442983e7092e32aa456c4f90845214e6e8807b00710f9e05c8d11015a31fa04ec18b031a027205cc5270a2a02b4229818b031a214c65583e71ba202e422e8e5d07ae01dc2058e41082210ec74c88ff0062025c45648ff8096320a05cc8531956149c28a80ad08a6147429180b900ee01cc72e8d5511fe3904046841509a6522474648ff8876023452140b990a632ac2938515015a114c0c5818d0172390421d897d18ed02e6056836703160d540c680b926ae25f413080b711fd0f9e4298cab015a01d41f34c7792fe00c46bf8049031e34da429c0d50a4e1454056845306ce0d5404389010072097c083808310a63972482c07f060a07ba480cdd1092f080c6fd41bd98f2042401c801506320d541b3825f18f2149c28a845306ba06f424b807500ee0a04480952f120a31dc688843d048227ea63bc45d1cba370421e826914192406666890119f5125e01c801506aa0d9c12f866703120c2424b8ccd19f637ec01a8c85087a28344fd89e50486037c6c88c7714a6379a642ccfb06ce0d741408083120337ac429c45d1201125e1848039002a0d541b3825f10a6125c431952c837b0c641aa836704be39cc66d8def048206f46b84c7986320d9c1aa803904be01c403d8c78990707fc6d44c7f80e20f9a63dc01501fd31e601c801500fa31e4a978ccc98f30c2401c801518f231eca9e886310a531ee6fd82431b22218c529841e98f30c2401c801518f236d40fe8d9110c6226a63cc309092e214a63bc5b708ea31d6a269386943b06d4557492180f603fa47dc1ff0009026e0c489210312026a18cc31911f628725b3c53f07061c52597cb2f0406371422d8dc0965f37bc22d8dea963f383c1018dde95df37fc1018dd494a34dc451dd2c9076928761b3835d007201ec14180710312285608680fa93db020c7f249eb8a7e1c52491cfb509a924064fe80b714850c6647d860d063a0d9c1ae818900720a1c18c807500fe020ca0f81071202248c50589dd052e0dd40d9839913ea18c43178a0d142a14f4a92492385222902482ca0f052228d2480c51d0a46136c67d8def1bfe35146f58e0908be130c528431986ce23ec1ae828712020c24083831919f637bc6ff8db508be09bc5074319840654ec67b8dd506323712480c08f007123ee47d810911f61a1c34280390a3a14540c4857d12020c2444d807f010624144918cfb1a8a37bc6f5895d833a11744f34923843a34346a88e6f1cb2067422e9458920b) (q (ReplayFast.packedGroup 6 0x223c38b4f93849a0db2153c2a704b13b4e9c592d29d6f41f47d1826f212d1b3e367870e992b3acc64a821b19513ace6488de5043e37e2756c6d9238d3aa636382e09d47078c19491709c5338a478741f38be201ec0f94e9d82420b7a74cc38325b21e2ca594e8d80e24f1a73ece7d0426081c8324e7d9db607ec76c4e779cee08241038ee09cef420410f8eda878b1cd41e246e58bc61b94739c5950bfd39be3258c4a9cc704840c14e5da31e3c3c10991009cb308548324db5815a36d2729c3bb11a536ae1c18daa9c8b01d40a64e41850e0a042f68e3d80ea1b9a649c62b192538ce29d843d0e2938c6a78933903de01fc26b4e299dfa07fc79841938242064a712c54729293886155811305bd386e39c909c9c2f0ddc3894e13a78a362a707c22b071a18bc39582d504b5064e05681929c1305640c04dff866a02726fdc63104b937de1138244848f183438c8247039a0b826f7c32717bd37ae3618ce29bcf459c8df485f8c5a1ca2328c85f0ca1378e29c81969bbf014c2564dd580e201e40bf4dd182e606b26e6c15d0802135a6e4c50f0a3e11526e2c1390556368a6e0c331067934de0e58d369b7b10fc9064db98e2a36d698288d29b674b2c3c1853f11a61c54056860d1f3936be28694a49b574b2c3c1838b0a7e25f4469871506c24b7a2c2c1550b0936a635382e49b4b184c11482469b47053ca394d9f83160aac96d4d9b8a7e0e0c6cd81949a8f13cc0c240f381e6351a6cec1e322f9366e98292d29b2f1eac3c34d8183a64eea6bfc3e92a4133fe0d780a119fd35ee3f3927e9adb1b1c1714d65a5d60eda674c54719d1358696483b69abf0fa42284d5d85ca294c2584d57a592068a6aac60504b5354605688d29a9f0d841a9836701c9352e1b0835305c1351e07880309a8b04bc0184d438d5e43aa352c2ad0d49350617082e31a7701540ed4b238c262c8a69bc2ab006134ce1c592db25f60ab42d64cab8a8e0fa465584aa8ec74dc41cf87629a5f1e0496381a29a5709e41734d278d4e0b9a691c2831a1a0a1a11bc42d085e08da072d2fb01ca0db2553c399072a2a9a690c05110c534261cb8d089a274b2c4704d1180f63ed2686c07b0dcd34261ca8b569a070ab41b64c9b99360b9a66dc38b19b507560ea825c99ff06b40d7807901f133ee96483b091f7467c47d927c99ef014c1f94cf5884a442420d4cf380ea07ba674c3e90899339e0e9825c99c70fa427c84b099b7096c66cc2c706d9088e137822299ab120c2554cd18fce0ed2666d2d302421a9c2584cc98732068a663c7e7076d33161d4836c997b04f40c04cb9845e182a65ac145195f155c0d04cab8a3e1132653c6112625328e1158788993f294c0ed804b0849326e1b082608d5b1ab44284c978fb61eb2649c38b03aa323e115825a9917195c32c85ac99130ddca93462786fe189a643c545294d321603183fa9907152ca864711865e1c4201fc03f1f2518a61bf862891a70e0c4694c7f808a3fc263cc5cd2a5531de021902a97db170c0ee425180a209425b7c3a521552db6230866d0bb609b43018652965f491437486f10dde48ba42ec5cb10b9294e02c8a52963f0e24a6e41df80b2077a57dc3a52a1d2bbe29784710ad918a629e8628942b14f4a088628941f157427b857a93c314f41da92eb0c5125f61c1853f0f064b2c0ca942525a525be1c681390d860b8a4b6c54f0a6615aa4b0d3670341162604c803d0b11257614a888492031cbc99a48ff82ae0ea418848f385060a1c05093b091c30ddc95848d38a7e065a436c6370e5107de0fb81ac84a7172412981da90bb015c7fd48539da207e476748499f5a3f0c0fe8ed284c7062c0c682628ebb17149fa46d780f2059a34bc07901fd197e0d98bec8b070fd4246c3dd0839108602984248633014c2104309818a18e2153c63101950a7e01293ac84c707140288030828f005498b40b9a67a1c5204dc0b9006b0a9c04d889b028e09e401c8083054e026c0a3827900720c6444d807b00fe0d9c28e835d0a460a7c10e8e591aa23434184803504c60a1c74e84db1d4609b442943099cb21174737429f854e026c44d814704f200e403d8deb19f60a7c22e8dee828f051c6fb82171b21051e10e814681370a9c04d8309191e329c13c896c806b181415383630a46226c18c829f043a083c72c8d0d1b4a018c2e482790072338c0128015006a02649d281dd05aa1a94a0f826501c64f8c3ae8088853f0a9c18c8deb1bee2bec10b85d71b220fec13c87ff199a1d8414f43198632087c10e8de2863338846fb42a7a082123413c809b06120c6415394391bfd0a9e04d848d04f20c2418c80390cbe020c153807b0d2e11842c142a7854e37aa34bccff043233ea2c1c5db0136123413c83090632160c01a803900ba3aca2c1ccd119990c662c186970b7a123413c8039002a077402e809b0612147429190411e9a098c577866706320ccc371840109a62cbc2098849040633346f58def0dae379a424ccc91b8a370436b8dbc8b07160c34bc09b091a09e4184803900fe020403c904115de212434b8deb04063702424ccfb040633da34bc03900f20d7403f83670502118434b953b10911a5e0818a0e8b07123413c803901360d9c1ae81890b0617942f385e1010a0a0c50a465f8cbe21746da465f8406081c6f14583891a09e401c801510c6) (ReplayFast.packedGroup 6 0x488a6a2c04f1a8957ce3c18628943b06e450e55f1953a322267bc5c719ed2a761988a9cabdf04d402d534b946e1abc51f5245a69606826abc55329fe068266cc3991aad0b3e1678cd8a2f305a40d65121a24257bc8bc81ff042e4912af7d121043e082492251799dda082c8775121a24245e40fd8213248945e68c481fd1e49448689090f9040e3bd264dc38b00a6015c64d4f199e3245c48bc821f1dfd3c66af78f1904123c42af7c20b040e46fa5ffc4e309ca2ffaaf5c2ab2bd557b635787b6abd704bc08f55e982b213cc26955e780f201ec7e154cd83725332ae4d5cf2b915796298852f17e1420e136826921055726ae48a0aabc716742c886c69d5307140e58ea8abc317f41f955df80f201c40c1537d86ee4df470b55dd93ba0a444f14ea98b56166475455db91c20ddc97655d99ec2090c88555d78aa60e64aeac56d2696068a17bc39505ed2a761948a9caba70c9c53954238736508a537c291052e29baa80c553073254026b6c2e30d364ee46b655d1904a1312ae7c291052e27d2ae6c37306ee2812ae5c54f09894f9630b838127c9572614589f8ab8f008400a813aab8b155c0a281a4ab8718a497593e2ab830e6457355bf851608a413955bd94a60d34adbd3db08a1566e19b83c89fc71e742f08fe293d70e0c3c192cb11a627ac056959aab471ad4ad154438d62510a62cc6431752481a5dcc5cd0d912ea65d48c5917712ea63588ba88daf56dc36b5407802e501aaddc017002a03daadcc1dd0042165415a55b7804e008407a55b5856a0db217cc39d05f1496e1bd853924b556ce0f78cf300fe05f2ad8d2d711093cae0ff8f2aa7df157c9f74ba98d5e2ea2ad7d15b069a1c92ad6c1cf20cd0b0e1b882c2ab5704f441b558986ee1c5234fc5ef0d3d31b62c8958898630e745ef4c2f84520de43a54b458a761fa25a1d2cb194d2c8e5918c31168a18546364b23968618445914b43985e2d0a436c38f10d933ee18f8cfaa87300a40119438ab530e3c1b652ff86f64bfaad3c32d0679099e133810eab4b172431c55a386f6561caa655a18db2138437f559f804e008407c559d87e2016a62cc6b518b1566e306825ca4d30e6c9345599871e18dca9d92f6ab2f0a8c1605595874e4c3aac9c3ab0b42169c32d945885671c24159836cab2316842d3865aab1f009c00c80ca8e2f18343538716ab1b5534ac5d30526c90aee15d8cd0ab13164c3325575aaea2e02ac3c12b2a79561602380caab070abc18a5581874a55fe1c383c6aafb0e545ef557b8dc654c48e346b387121c9a355c6ab0d66163aabcc12b0d6a0b0aabbc5e50b5955d67378c6eaabb1a9caae557388fe1272a15c4e128554ce61d49338aae30e9448052ffa5fe1f7cab7c32d07690aee1c182baaadb055ca1a533b8246049c3a648ff8b8a4cea0f9d51302ae07cc47f555f8b92557aab5c1e9050155a6157836caacf08ac97c956584b6558e0288becaac30544a39555f80960772aaec1cd0581556e3c5888f0fd155662df85ff0b3a1b22aabc5c304b9554e3068450aaa351ac28f9372a5b34bfc3c742bb8f064b2c96c82bb25a555361bd853902560652a4cc53f02565262aa4c39507694c0e1c1853f0f064b2c9814cb5873a32d2aa3c5910d914c0e46993030e2955160a782b4aa871e0c0ca479180b23e6a15fc7850f8a0afa17cc1450aae0be43c881a0aa8316fc3644b9997322e2c1958bc697330c841928b9887870e8c1e1553da6360b0aa21c53f28853ef629f83831f7a234aa9dc25f04b654e60288fbaaa6f4e2c39e50eba1d6429aa9ac051009e0b7aa99cbdf2a631b64632552fa81a18a2a96c3a3120154ae1b98248a7630e349d8872aaa4f0a1c141807b26c554961c686c32a471524395550d8a8e115428f84b2a9bb4f5c02582dea97316742ff54b3870a4ebaa53c2091e1d5296963813d033d30be30b8c2ea92b0ffc211548994a61142a3cc4eb090251ae1f49342a8b307240e38282a8af470488182431eb950e607b9522a7af0b7c9dc81da84974f5c125540b8e16502a438c7af10e150de24084eb0a8e0fa425554318b3618eaa16d42500fe0a02681c7091a05509614382810bda1b9aa0acee11db607fc76c5407802a03e29fecbdf03c62e02354c6a90e854fd634d930d0d8d4fae27584aea7c70dcc1db53cfa5964ac29e3c88325614ee616f85cd05c533161548cc48ec708a43b153b185c217246a053ad87024ac211bc23706d94e86963937118954e2e2a5862d0e554e0630a872b0a9630ca6cbcd9704914df696b83b6a6cf4b5c969533d8a8e113299cc55f02ca06c299ac39b17bd1d8e325876289931b6423f84e1028a132298bc3a5257d4c4e10a91789f7b1e2c7de41f383e60c5296fc39f15cd49167808ee9042a3c22917c5210a2612b273bce771dbe41fc10590a6a33f4bac1da51478db211fc4b0c55712c144be39e932c9bc70dd46f15061a0c24434a358f18a0c34184105821721d944a62fd868ea2131bf424a8700a1d707fc83f4e9d839a3a7284bc07100ea0a027c9c15b29793c86790918303fa445a163c38b058e3e4a830ceeb03fe3bfa815c3f32062014c12c50058b3e169432d500187161b0431a87249ff70ca48454e738bc639cc3704ff18432087410191889fcb0e0c96c4db3870636ca7e1c2a9062136e61c1853f1b71394e0568e529f7b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff405093ab07f636fc02e806300da179c6868c991a9204040ab80f68c1f21843068e151c7e170c38583690e120d5c0e285e10b5a00740ed825f1c2a38fc2e181c50e121c2c2f085ad003a07740ed87711b7e5ad41b48de9040632640808d80853f385471f85c32d6a1c2c38481c516da37a414f85d30bc2179c7238dbf0c06506214fc70b0e121c1c2d6829f134626843078e510d12391c2ed865304ca09acaa58dbe96db30744bf85fb0b59218670a8e3f1c72341422e8b6d0ff221846f44b6d80d21c241fd83f90ba6177425b86df1c992186385886116da391c2f0865b0d12394270acde9043608741028e15193236fc03a8fb52d755af60bd841aa6ef01a422e9376ad773924726554f8e161c2438381c504f2172467285ad0bf618e269cc70b0e0e34e431c4ddd8082553a69cc68b1d11337e21c843b1a7209e466146638dea198a354ccad043a37f2331c6fb1c5916e625d8ddc83cf38fc2dc8cdf1b9e01bc2ef81bf079e144c38385210242126463b84b30fd6198c9c296bb2ce24eac2f484b71d3e1b8c17581e70c9a1aa46304cdf8e1217c466f56bb8e121b7c37084b7060e59c46e7522f8b9a48ba7ffc0551ffd3b06374922f1d253a9e75386e91d815ae635487eaa45f1c243839037245d5ade6f082031c2148be91786c6ad6b1494289844f04f21132b59c36906ae075c0ee85c904bd5ac60c78d7cad5f55dc0e285cf0d5a5ab66e796ab840637e2724c6f10dd23854b4a8e48ad533aec3748eb8ad4f180c334861aad4b1294b51c6e9196558ee6468205192155de0e285c32aed1ab6385870907ae58ea30cc8570d5a1862b50c5ed0e161174332827f19015a7e33d866f1c053ff63848ffc89971c24265569d8cf63282265c5ef09961b7a71dce490dea38eab4dce650dd239a2b4ac7090e0e5a52b4cce0d0d32381ab4bc07d01f15a5616a8bb8aaef1c2c38483d72aed5a4e385852506d6146c2898e4d1c6a0f5c34f56918dee39fab47c5cf0e121c1c25286c6ad1b3a143788e1cad0b5a1470f568b8b221b7ab44c70b0e1207141ea85cf0b595a1e2da849108720f7a717c6fb0dde38bab42c6f11d2d31d621c85b718ea11ea966c38925995a0e11f8f4e817311c430880b8ad035a04534861714915a0630a86131495000621c85b707f600049c354538a8e514c259567fa82a085c1059064acfb0e5c14a83b7067e09d2b3dc6310d2159e61cc855326d91d8e06f8762acef1f7c3f2878325962084b3ac87325a555261939548aa7315741d281ac86c70b54a9c435d86c60d741884e5d9cba081c0fd8efcace707ec8c156718bbe4ea2a9fc43f008254fa76fd06920fe07f476f566fa57a06e46b2566d8a8212aab35c1fb1e094abe28f85110955497692e92ae9e4f59ac77b8f2703f63c2ab35d66b0426081c87d566ba24607f48c55299818a097292ed29909224972966c7310e4d13a62a084e9259959a629f856926464b4ab33cfe5281a0682b32c3890e620f1ab31c29b27c559862fc83290e05539619c94e4a7db0aa419a93ecacbf21dc70b565d870e1dfab2dc3770536184ca4b93e2acb321ac423487b85360eca2b7d3690add217e1c4872f10bd20ae415887a9d63158c39e46238c463ac2b2bc3712add59562a784e30ad552fe9b286b7297d594e1bd8194a07b01ecaa541f183e207bc2c8903caadb0cdcab644c98aae13226f5c1391bd51dee034877aac4b0dd4b1255c5873a57126d1c1311b45283e2a08a0ea86716fc9a3436786ce026c306835504bd4bbe29b92ee91e751644794a3980d228e28cfc3cd286528561bf8a14817314c405c4f2586ea467a159c18b05653bce7798f24aca30e5c1ca8b58ac9f0e04389564d86fe065ab25c7832c3958961bf9624abeb06e4afa564983a657bab23c01f002a03428cfd19f032d224609788909e2b3c540fe9174ac8b154c2a78ae4ac87172c1f956418aa627cab1fd30529954b164be88d306c24b12b1ec01f002a0322922d2450ad958ee2f985ac99ef112c67b5639a6a21342b1bc21703fa466a11ac2350c1558d61ba936cac670dfc0ca5631871a1caa7bdc6171ef558be14b8a06ac5b0d641a782e0ac574da419e4f3f887e3cfab14c1f9041e3c12b0dc1c52c3536061c5825b1b02097a759d061059e37e4648820b1b6d325664a8eb2ac4f0d841548d22ac4b0e0c58c42ab80320aac09993d69e2f3bcc78b546f890a51bab11cedd2126082c83e53b7855a4eda662c189198958863179524992b325410c821d1c453c661ed85a90b3e1b842684f079e0e3c62b0fc3db0b52167c37084daac3b0dd40cb561b8392096ab0cc52f0a5a2fa278bd1bd1e2e084c88556178b921902448c489112158562f3868eac27057c7e156118b7e170c1704c058a6214b4602560fa5924f8a64dc0591935583627184e515ad45de3a8870093c30dfc4f050f789c6139462b4ff1871a546c3954f25a21645dc0fe8f169e0f3fc4783820504363c02783cff11e1208047924ef3a1ee3c1c0fc8ef2a1ef083c10190f6ac170dd447e5609827a355ab03c9db0c5227923abc5530eae067ab02c8a1051a2272b01c62914e958060618030a8df0aaca3755ff8b924462448c2ab112153fe2a994ff033d57f61cc83b6abf7276c14b89e2a76f1af49db50eba1d641a2afcc6bd095d57de40e849aabeb06d44684dbd9b7a) (ReplayFast.packedGroup 6 0x3a2c25584911d16146c2898d7d0af2159c612419d833a391c20781c50e121c2c1eb85eb0b5a173471d419d881e071430086ad0b9a002c21c860f1c0e3ae43b881c50d5a173468d8e9300165ad428d835f0a2615e46c181af0ace2b1410d819d1c5a45146ad460f8c0201dc2f9933f0c1e1bd46fa821b1c3d183e28d8521228a248a300c3d70e161c240e286010bd616b42e6860f1bb6103c37a8dca8c1f081470386f5081e37d2300cdd7040a380a2c5c05d07ae1c2c38481c5195232c42f585ad0b9a32cc23ac6e90dea32dc2658ca480bb0174648800b00ba326421c8ca90cd6191430696b506d20d7c23a868f16d21b541418c9500fa3ed4b4a96a3196d0176005866b0c8a1834b5a804b0b1616c4300868f0d5210e4a9f840f0daa183c02e8ce10b9a1bd467646d58c8a0da41af828713da2da4136829e8d5319ac322836906be1aa4307828713da08146df46a98c1a0da41ab825f19ae10f41208b248c03002c33586450c1a5ad46f4868f087230da02ec003038a017402581db0472146c1eb81c50a261c2c292836b0d3e16c400584392d4e216c3f8930b19de1bbc2078ec08b17002c335860d1c7e10e46fc8e3f0c8a5ad428985210d1e103c745858b0b9a3a842558491184d162eb5a864506be07143568c9f1b9e4c3c1358b6889b7174c2f085e30bce39847348dc30c061a640df874288eb099413589ed1919079e77883cb2d35017672496928017000c72a95771ce2002c0018e552aee39c41eb870b0a4a0dac28d8513038a173434f96952d19010638587072c2d002e73f86e90dea3a142658e6c8007000c0058e71008239fc6f8821d043608146508e1d1b8e3bc49c840419be2087410d8ca107963872005c0032d6a170c69c85c300060174b5a870b06d21c241af85130a42071473a800b1cf6176c30180410b5a178c2f38e851b8e079c66e8df1050609ac1018201194238743fe83cb0e8a342c73f8d310966118444341e7837e16dc1e78ddd0fd64e143a186d52ce1010600e8863000639d40058e7b0c06176c02e85b72d6a0f3c1b483570a261c1c290825f008238743a283631a6212cc73f849918ee26d444996b8808337c4012836906be08641008ca11b8e1ff4143954a8017000c00586891d11002e38593b280070174b5a870b0e12071400580410b8617842d6801d10c6079c32d801d06d20d5c333868904be11d421c8e110006347c3b896b70c1e32ea23ac6891d69079e38587070d0a18e2020c05d008210e421d81e71d3609e467241e78016017402084390876079c23a82790d0e33c223ac05d008210e46fe86a9043608147138dd31de20f2c1d786e91d5d079eb5a865309b63a6a020c00b07ea01042c581e708ea37e22c5c0410016136e26d81e78e160da41af865b01fa17b414040418016199c020858b04f233940f384db197d162e333800b00ba0fd43b38e9b1bf2000c68784758ee2373c101820119525af471140038b6e01a422e84750c022054409800310ae4cac9c2876d0002038c2c5828b0c351d9e005866709b6079c14f8cfd043a086c6408d011de20f2c68e86e91a35136e1fa877109b636dc10e821b191a5af46dd44db87ea082c102820919225af46f241e788ba51c49bb40418016017402081e70cce1d9c3848dfd1bf233f42db8ddd0ee21fac6db938504160824b388c911bca12dc1e5911d2729079e020805d0cce1d9c056800b2d6a1a540f3821d2616086c10287ef102e11d423d8563278a136c3b885ed2d42340471e804b06665aca26dc0ad06be323402592bf2d65079e056836906ae097c74d82411651010600586872d6a172400580411bc2079c10596aa83cf37847088205195208141008e2307963ffc7508ea71a6a079c752429f9a1e33f41028cf880831c243b887bd12fe117468f400b80ba5ad43858707038a010414f866710c23aac13c85c90c8233ac11c8e030876002c22e8d1709b632c44328e9f043608147158dd707963bc4b5448658d163af226dc3f50e12146c290821d0432080c74f8e2b1bae4fdc2f38d1109b63564a5d8ebb09862612430c04100ba16dc21c88611962018c01d8cc090c3017421c860d053e0104b5a868f0cce1c2c1b4870906ae07142e1911b16da117468b825f0ffb012c307c10127750a7e020805d2d6a194c75584391c0619e461b4041ad6a01741fa829f08b6010430786531d36107c20d8dfd043605ec71346538e161c1cad24041ad6a01741fa829f08b61c2c38485130e0e14840e286670ca609e42e486410472218402094bb12fe107c21d8ccf0436334c7ff83cb0966337c6768499132d010602e845b04f25ad438587070b92190411c88610b3e010421d8ccf043608741028cd318fa332c1e585f119da1ba4677404180ba116c13c96b50e161c1c2e48641047221842d98041270e4cac3fe486180163392020c5c904f2010c0208cc32a9e333c7ff821b19a51ff622d881508e9194eb5a805d0d1e0a7e22d870b0e1207142e1829f135216b214fc5c308b61c2c38385e70bf618e4307836906be0a0c14f460f887219ac60e429f9ba637f4339826b16e10176b5a870b0e0e385471f85c300ba390c31c868b1ca1017670a8e3f1c721c2c02e86670cd64ecc723405d9c72183c723845b0c1e391c2ed88611c2a38fc2e18e392d6a1c2c38481c516da0a7c21e886519ae)) (q (ReplayFast.packedGroup 6 0x1bbc734419d833a086c14f845b1c32395c73484bf02de353214fce611d7612ec74841e780ba000c2e7903100161c2c1ea8709274a5a7c52985f50f36313a0cecded1c1a12ec6fa400b800640c42e78041082a102c02e85f514a6002cb4f879b033a37b46db8e031bea082422d8de5187a0f2c7ff8e07092a34a20cec00314a601742fa903100161e6cb4f85cf0082102c20a820506ca370c6e58dd707963ffc22d8ddb0b5e3492005c0030082105402e800b1bea08146e5400b8006173c02e800b03ce0a7c81b8fff0cc5002e28d80030b9e010420584150a425a242f484d1206201740058a530e121c1c363819c83cf000c2e7805d0e121c1c24a86c703cd0d96102821b1b750a7e69482051a49079e70382051bb5067637a8eaf1c0e18c433d8c53040a16e46e1405d8082002c00185cf082e3a6c13c8ce500ba3ffcb588d3480bb010400184171bf2105474596891c4608046e785f10de63a92020c003033a010402e96af00065a2472d85e71bda080c6e1405d8082067402e821d1bd901760018791008207142e786ad0bea0172020c0030f22010416a819d193a32ccabb8475195101060ce80030b9e07140f38c9d2aee01020f3c19d0006079cb578ded043238620f3c5f5192906760019689033a179c64a80030b9e1e4416a81e70e160f54384819d274a5a242f885e706ca0a7c9ca436580163a6c74f82791f7e339214fc21d03cf0fd4385800307aa1c242e7819d274a5a242f885e70016294c6568ca9196232dc13c969f08b6079c31890312d4a108a0f3c10d14a906760019689033a079c648969d0ce632a42f08cb083cf067414f867b0ce6133400181e72d110a7e0ce86670016000cb4487911bfa194c21a829f00ba37e214fcdb70cce1c1c2f08e0308b63844a4885630e69067600580032d12067414f83651bfa37e413c85e1199e3efc701436580065a240ce829f06ca079e2f081e686cb002c1018dd31bae09e47df8cca853f0da41af8c91191a32a42f082831962116c13585fb16e10676b1d85f5000601743c84041992232a435686008017002c1b5804119523244300836b00160104654800314a618341b4835704be5a242f88cb7192a0d8cb51404186d6000cb4485b1008217b414f8e5b033a37b214fc0410006294c306836906ae097c1b296890bda0dac265845d053d132e04b8a588083000c529860d06d20d5c12f836b00821a3c2c5836509b6025c52a436580061e4402c83d506ca14840e284ca8b1716c42c58e608b63102c001458b86d6183434780410006294c1b4835704be173c28985210816105472d8ded1cae162c10d8e1907963ffc7328d2d095e16be24a8c3c8b17000c205879100b20f541b28521038a117c68384cb80e20404050936326ae16146a2811e86d7000c00596890ba617d4abb85e10bce132c20b836a89b7117422d8d1686d732746488cb1191a180c22d826b28524eaa005c60d00160dac001968909b655dc2f5868e89b7000cb4485fb010e108a1b5c00b010e000cb44836b2d5e132c211851b0a4217842f185e709a2133426d82031bea37b4706845b0976311226dc51b0a4213446e18dcb08b616e462244cd9c06080c6eb44cb8cf219ac6fc85e11c050dae2fa800b010e000c3c885cf038a108c356805c81073ffc257405d810e0da41b5835f192a0874759400b80065a2400585ed0826136a020c6750cd63a7a005c003080e104c043860d2d12174c529836906ae097c347800b0cf208741018dcf0be232541b18e5b1d423a7c75283cf00c616d422d86030d320fec4cf94768017000c209860d0d1e294c1b4835704be101c04396890ba61e441b5835f1bda380c6fc83cf00c6116c301866b0b620fec4cf8c951d661fdc1b185f12d322142001c1c50006162c35685af010617cc020957700ba021c00584cb1c7e00ec21c93870fe61d8499f8425099a354c02f808889970714001858b0d5a1734abb805d010e087470386e9084a132c706458b80ba000cabb84dbad5a082c10e8db683cf080c6e740418082000cabb805d038a37e46fe820b0b921ab46db4041800655dc1eb805d2d6a1c240e2821d04063a6c6e78653008217cca5d400380ba021c20f805d000638d401d800b2d6a07142e1860f1cbe16dc21c93870fde21640f3823909b6398432286670f39136e335942e83cf000c71a800b0c1e397c21c805d007616dc9c387eb0b860f343858709038a44c4431801d0b5a179c26d8dc31cca081c16a8e1880bb002cb5a80030e160da43848357038a01742e195771c6a327488d81e70c1e397c12f84390c8a39845b687fd0b15191638587090bc216b44c486891cd5183e00195772d6a194c3458e6a83cf000c02e95771bda002cb5a86670cf2194c72f405d8006017464e80031cb637b40f3819c8b17117c68341e78006396c6f681e7043638620f3c00303cd06761028dc280bb071402e819d0b1632b42e486ad2c7518061028c8c8b17103c1eb96b50e120714917858b0dea1bbc7578ebf0ca601042f794ba8b170f5c385852506d6146c28981c51d1e3a4c2e486e90d3e3a5a0cec05d07ae002cb5a870b06d21c241af81c51d3638fc65482790b92339435685ad1bf210ec6e785eb1d3e0a0c1358097141901761eb800b2d6a1c2c38485130a42071402e858b033a38fc74f84390bd616b42e68ea1081e) (q (ReplayFast.packedGroup 6 0xf5440988ab089a4cf42288865118a14340da80ad0ac616942cf866511ba020c290c0ef0a4123761d194df12a223a446e88cd1987562c92d495181de06ba455c8c5200a1a1c661881313b205940dc85a50b3e199407783ab0352042c66688ab2a262542666c16f0791332e0568108998740144098cc193b205940da88ee997f10ec21c8f4090b70e64b31469990b61a624e6c9cd11ca059265dc179096532de06a8cb3815a041a658d0b11e7e4322656c9590db2270a654c00304b53296a85862899430dfc1208196993f17fc71b4c9d80060da41ab825a993304f43314c958a660dd4b3c4b4396861f7a648cd790f7d323e15493d691cb06d44724c8d9006211a640c29727c52026404856898fb4da41da4c3dabe6210a4b9c46b0ad925ae04b810a91b315442a988d892cb45b490381f9236d22ae45585b11026137427984f912e625ac4b283290d5e3b4a613c16511d13096236842922a13076001889496e30f5c2af81592a32587a5b6c53916d31ad49714725871e18bc3924b25839e0a5c88148138a96204a4dad54d28c6127a133c2a304cd26c623694c68d9b165c2d486c90d9a26b62a4872f0c5e53aa4d1c62f191d26863978838933f4b5c47e499da89e1c0a4cbc097083d26261c682e2930f0f541ed86c30a9212ca4c2c6af11ad0be615183230db20be24c1d20512ff083c79b4943a22643f41018ef892770f641ea8637018a4c7a491c3390791235e1bb949e91730df497493649167157caf448b1812e061a449c3d507b61524256485b8d5e216a443d24d087e3df2432c16513b12186154833307420c4241dc46b1075216e358893a90b313e409d485785ce05e417048519cfa3b7a40ac493213d204e1ec83d529f51ff62d888c48dd3151438383d907b6062437447f385465262180c30123a91fc62ad84d28f370d6c12c476787464e3a3a1d65d269d15de2a2855b0aed1ba62ae85288dab0eaca87446188c22682356c23d1f011aa6a0b849c8d3f252c09596528d3326d435a89428cc7154c1ce92448c8b02b4228457582ca268a290c3ab035d136e27d857e899758fc3144499866a584a24ac1c103861d2a0b2c52109b6132c4d8849502ca1c3474c89b10b2e16a424c86c72195132e0b284cb1ae235d42ba90ce8997132c2d8c3d707aa16c2265c4cb0a4222ca265c5a90e1a14842cb86c7092a132c35790d48a43191427a85208ca70eac0d6464589b6272a2d8c0970839136e0b2853f0b62191426d83d510861e0c96588d316ce02b4aa94645892a191442187832596234c21f8b668c8b059429f85b18ada162e2a685530a9e15441eb83db11b257a44ce44db82ca14fc26d849507aa210c2c5898309f216c224ac1650929180632585ed85264bd226dc56d0a9a136a2d7c6af2cd1136e1eb83db0ada4cdc2a989852bd2235a24ac3d52161059626d849502ca0f542d785ed136235ac85d8d670aeb15d42b992e48bdb059424a84f5139516be38685970b52122c36383d50d5e42da24ac16509ba14fc2d78495108613cc2f645af8c8a0f543c188d3015a4b2c5b3860d08a2264a26dc1650b5e194c30084db0a7e198c42192cb16ce0f543c188d3015a183422884f91305198e26e856b0bda154427589968c03059427a86011305136e4d889870a8e136a329c58b0c8b210c322816509e6059426e853f139617b62f6856a8c8b13ec0b2c3d707aa10740b280970b521c342cb85210d8e18041ea88b3115e1abc2d790b682cb0f541eb8165083a025c45c460f8b3e165c2ff46018a86136a0c8c43d216905961ea81650322210c3c192cb0b62125446992d316ce02b430684510d5e260a0b2c54d0aa617b4a9483d71e32059447745ed8aa2153c4ce45e989c626b20c8c53f0ad60f541eb841d0322139404b88b28ba713944dd449587061e0c9658e3311a5064624a83d707aa10740c880971161064623581908b7316e44bf8471134116e6235846f131116c63c192cb199a3f922d7c43b087236e22c5c78325963f9424c92d28a430f541ed85410a4212b42c3c6a70242366a290c3d507b659b226dc3d907aa5474227860d099b02b46dc44cb8922124c6cd449587b20f541ed854709564cf422786a70c1a02b47de4421808e1082180d1eb0986413217dc30105f511d62c8859b0c790f9636193ec87c70e0430985310e290dae2db8ddc86cb0d9481184bf21810d9625e84bb204d0a7e2a08578833b0f241e083890e69020e2c383e2808b20842b54041808a0f92005c5452599000e020800b1cda000cb448791033a387416a8e7f0dea1bac041419d8de61bec041ce850bc639c202ec8430771010602e800b008239c202ec41300050106020800b1c3a5a44b4780028083002c00196890f220b5402085f12726000cb4480410bce002c73840418016000c02084131ce10106020800b00063a143c882d50dd239fa020c0032d12178c0058df11b8e0814738400b8006010420a805d00065a2400580830be206720f3c38325da2d9a0cec3651b6e08246f2408380ba002c717805d2d0a002e00580410006173c28985210796020a005c51b0006173c020840b082a1484b44800b0be21344529805d0bea40c438583d50e124e943cd969f03ce0674629829f1c063a4410d8e2b07963ffc75c84951a790a7e001804108161054b44800b0be201740f3845b1cae) (ReplayFast.packedGroup 6 0xa0497c85a904b126ee09087831fc926d609e89a9a58e4aea4c9cc8d0881261e3c192cb1fca4b843894983a58e4dc24bfc6b1065a597a178c539025626d2176c2f105da4602177d04f05de410a4bcc095011e00c200ec0a1009e00724acc2e514a65432020c5bb09260102302c6050bd616b24a8c377053a57f24a5c52d0ad516267f2858911a515f62a1857c927705440ad85b89267014c67b83f30b961caa00ec01d21c9245600e8ff09213007469b48f3803a35122c2c01d0b0903ce00e80f291df007469940e5803a0392474c01d1a9d239600e88f28f7b00743de48dd803a52ea46cc01d1915233600e93488c3b007430e48c5803a541a30fc01d0c3d22be00e951a913f0074a544893803a4ed2443c01d27491afe00e86be8b5b00742d64031803a00c2440c47f107f14dca5f414d829a0c540f747fd8b7a18ee345863a8e87000c10882051b1d1ba60018d948d9b30bc3ef4699842207e46e7466988722ca232fcc4916fa192c634463d803a0e9c11582a90fb2367c0c683672a6a00c4af3956a8ba701645298f9d1f3516e600e80bd2c0116a600e85c90f79098e00e826300710bf60c382fd02fd15d62ba85a91eee10e47ba45a9887a10fc9244575a4e23e0421d925087b7287432f8ac487b3588c1ec8ee1040642021ecc21d040a3b6a1ebc32b052e0cf21eac3351f6d05961b894aa803b23141eb83d5012e007427c841c803b00741ba8951139614cc04b816511de15d42e995010c7a035442187831966065a0b2c3d902ca272c27b87fc82cb15d40b289d907b200741ed85330aea18f44218783257a04844c38375109a1f9caa488c5129625641969513076a03bc1cb893287b70f640c4857502ca138c1ed87070a924b942af89c287b70f5c1ed88b3137916963f3859f86ea55221ecc951139614cc5b88575003a167c2d485a50dbe18f4421884d0f061f9c1ec83752a9225642cbc3a902ae0cd441f458b853a1a022bac57513961ff426e84f709e200744dd81b311de4d7c3748959195a276419395ec8aeb06e400e408381de544a017c8392c421cf2015c3ab22dd00962af8520803b25e401289511396162c00e4025805e020c36685b0803b25444e58575003a165c47289330cd2020c012802b01fe1a641498fcc8b2f00bc1c388c50e8600744a889cb0b3e165c1d2958115f60f0439a85ff127616e444088410ad213742d2889302ea38da440c8c5003a25444e5802f2b021cd449d85b9126619a499989d3132626a432593fe8cd315d44a889cb036a035433488ee90270e0c0cc4669805e0e1c00e859f0b2e0e94a3383c102de05cc64f45758e8600bc4a889cb010619a42ba88d90ada210496386cd0b6223bc409893310af035442b481383460e7c499474392a214cc4e545758cd2231400e802f12a2272c2dc893b0aea11bc4e64669803a274c462859f0b2e17fc33489330bf20a4c849433387420cca366c02f0106167c36683a30456219469146cd805e167c01287428d33192c4d445b187464c3a00ec8c5005e0e1c041859f0efe00741d1822b1a4500762cf85a9005e0e1c3bf86e11026165c012801d07aa0f6c9a78881074a2bec1e092bf195a077436685b10a1a221c34c8cbb0955221e8da916b03f248122d8cdd10b6122064a889cb1026330242bd0831d6d204e01780830c5e1cbc3484333866620fa307ce2903fa085c8d545e9910217a4106821103f246222f4c8af03f64c4a2d2c4e50bd1118607b828483b71fa42719398819b4e641f1402f8b3e165c1eb802f004a00742d483d5005603344628097083a107c26e84f309f217d4307885f0d8e1b7c0ed810b01aa1694230866925ba55b46568699240a25fc8b545a5870a204c42b446192a2272c299802f003a04ec443877f066e0dbc0be813d0b4a118434c871311121d44381832f036a2332443c59f0b521b7c01286e7195a165c2d486c70d32260c4a1460f87aa0f5c46280970c1e107a334c3a50106167c077828728ce0a141a98cde8c7b162c2b545a5a9fe309a230c8e9036a53fa066c597003a237406681db0009033644f88dd0b4a033448a823f23b503362d2888711ba020c06691df047e19dc48440cd8b4a0f5c1ea889f083e221c46e86691212090c11f8f5f23a603342308fca8b4b227c2d28597110e18f446e92790422477244fc60f110f221c670801d0056034466685b0910f221c397801d11ba165c0ed8005003a00ac0688f7d23c608f444f488791ba221a2dbc5b72a7d339613b82fa91bb254446e89ca99c3020c2d285970d261a3c397864099bf40e41e04ca986d232a266ec0c5089d335e00296291e29334e1d481ac999f083c0fc82111e11333620c810c932f354408440838106272c4a8c4fb0ff922f6877910304063bb2457d17103fe46fa44ac43b1f11221e015801d019622f445785a50b2e227c32080b71ef5219619b940490270d6495f4083918a0f541eb900501061a244cb40838106264c40990050106264c2cf8597004a00741ea8e891d0e478c4328887250e1a149408211040a001444a91a290cb21944bc8083003a00ac068958111de06d486748658b4a167c43281b711de231433288ab81de25aa432d00510ca1a2445548dd9026264a455c8c507ae0f544cb48658106264c867881388d626a234fd11722ca081488043d98d3e26ea041d00507b2)))) (q (q (ReplayFast.packedGroup 6 0x143c2a186c709aa034417281690219163629f8375076e26dc9be457d84c213c42ad85a10b5615f49af81590dc2135428793bc8afb06cc13084f106ea0eb42d38599038e006c0e485ab038a239c29f857d29ea4f842bf85430b02236c36388d5255a1abc44683bb118e1904345858d015a063c12c838b11f6346c21d90128b1b072c0e2925b0332232c090858c918f235400d802911c6231c0688617016e3e42471c1c9038a1e2412e88cb015a496a2bec8e70ab6169c2cc801b0b561cdc47191ad0af615f446d86c70b0218e446a861124b926fe0e581c50b1926eeac88282936f1a9c3ef89bb05c92636a1c9604921b24344f0898c84c309844df498f8396071469e42618b56168436f89d5131e09840d9935f11d5263e0e381cb038a0c7419683131a8a251a130c53f039207144c78911136e1e0c96588d316ce1fa4056860d04c2251a4dbc3750fbe23f41da88eb072e24bc91f88c0931f0dd4460898f0fbe23f41da88eb072e48fc497498f8f064b2c7f288d30c524ab409080ad131e32b44db49bf8b56168436f8375039607146a889d5137e25546a9853f072a1b642cf8f2503ce32ec3ef86a70d621e0c4a38fe502420b9c1c58911048641e26a8cd511aa70c9c4aa4d51836627544df88eb12aa1b646a489b71a9f150427b93bc84c30e2c1304d4d83f208448d44d498a6e1abc270965e9a8b0d3c69ec2df02723aa2694c531036e267e1bb832d133e1fa268cd3232ca9343e14f8541250934166828f411a02343a48bc395072e233c17689169a1f343c79c4d0d8a62385a67ec28d076132ee9b383b492cb051465d493789ca252a137c5530a660ed479287dd015a4b1c13748cf87320e5446748bb8a6215aa451cfe505df0484274426f83460354083426d84de09b48ba42ed838e07241d588ba82db14c49be4023926e228c01183a307420d3c2d085990b56072c0e286e1122224bc14582ed06720b7c0b6813923ea0f24754872f0bfd0bb60e3833912ca0bb4177904685db0bcc176917092cb471c176904e926f24dc011493f838e071488b9673239124de1d0895491e31a1488848a380460e8c1d089471222255449781c7038a0a2c0f181cf21d9074611481d08047008c38389d50046228c2cc85ab0e0e1b244888357078e23c4358894691e31c1c2d381c51b5a381c11f8eaf0ffa084475048a380460d5c19c83c08e87071c0e286991bf236540ff8db68d33071c0e287430d32369a011c1c90396008c1c4836d1a52025c67e489d836a15ac406964c804724fc49b88f1070a05d41df8023113a16642d5817b0d92259467888a3096125962cc85ab0d92006c0e280291a8a3432451c417012e228a478c93f0392072c1b680971a51008e49b8339126e24fc2cc81c70036072401185ab039625941b680391a521b24080828111e223d47028dd904d2346269bcf63031e402a4b2c3bf0b32071c2d581c50d9223d44b24937922224fc1e08385113a071c0e485ab038a17a41e495411a6e1a241418937128224ac0e7828b065e440a49bc1c5038e17a420b860d003600a430b8d3d126e11446a2c097019134f60e2801b0052025c06486b11a1934de0e281c70bd234962d085990bfd343668682430482444a686cf53047e3d8a49fc89d127e34946864d339eaa3b140fe8f489a4b0e1469281c7038a23d4790823f1dfa080c8804d0d878e24fe0e481cb127e0db467ec1c5038e06f249fc3bf070a071c2d581c50bd255040e281c7128621442f485a10b3217fc9158cd7127e159c68684f919e333c467e4d0d838e071478b4cf18d6233c244ec09b25f62274686463b8b4e16640e381c50bd218ec7934d0d870a251c6868d258b3216ac36481c7038a250e4a18d2522fe07f478f48bb81de0a0244ec09b25f60e1469983bf012e227234fc1c7038a1a7a44ecd371139228e4518599038e16ac0e281cf0d9222ec88b8d39a2c2081487e4d37914616642d581c50d92073c45d916c9a67025c451832f1a6534d689191c1047a3dba699c3c90b4e16640e381c50bd218ec891918b03f24702698c8bd1a5b3c440fe91709a53006c0118029019200e201ac1c903960e1cb0d803506d924fe49f86b1138922ee45d86b11145237eafa88de9a4b083c0fc8f0c854f0e1c00d81c9038a00a4153961a9a3f150c9f94d1dacfe505484081fd20e1346e00d802d0a8204ea68bc39911d5181e3039003226d34460d988a89a1f08fc79d4d0d8d62275247ac8f50d622432685c5530ab2312a683ccd9067934166809073047a4252680c2430482419a67ec9410d6a26ca67cc34f062133c6357893899df055c36f831a80d7071c83e81c520ce071c9c181fd1dba05bc20c8411082e407c8488175211e423403584bd1fe616ec8cf4ced88da4ffa523c6c3148d33ae2f2913494075a044fd8a030c2228122d7c4e50b5d33864f3846b13c90a1e143945901e532a600183691952096434388e499bf007c00a80ca999b0e94b324cc1828a0c8c36c839d25a932ee2709146947728ec0d04cad8a820fa499784f50a3e12b264fc2a9066a0b8a646c7050a6e1efa645d0ad214a1bbc8534c2f872e0a34ae14c27875642aa5b8d0091fde12f480346238466188a50ec3ab01de06a24ecd2c926e1274e1468884939b16fc99849cb8a9e252a4e1c377292e0eda2d4c22b0b5126f611593450b53) (q (ReplayFast.packedGroup 6 0x23a24c1c983137605d477249bb93061d1430cc61920f1260e4c18ee50ca3194485649839b0a21fc83c88e9a15a083484d4007800e437c47484171dc9001e00388eba0f2084484d4007800e26ec4748ee5082a01a2474c00700e2437c30c90790e8a42b46c2805711d6409c4748207210d23ae003807121be104c30c90790e8a021c09e81848ca3086484d4619841e426a2d9c20521350f7e1ef907880e3087484d40698dea435a003d09b00e2105400390df00e2435c2d9907900d20f2c30c406980d2437a30cc6f521d101c60388ee48c071dc487345b3800e084486f4071800e087486f40699306435a003c007219a01c47d3806921363fd422e83f51b0a105c2098ee521ae00dc101908701121d649c283f906ca01fc9fb88eb215a083483c40718b6601c403d8ee50bab421c101909a8b67426c2d99079082e3b946c288eb0406421a2d9d09b082e083c77243df83f2426a003c4092181000621c86030cde17542d983cd08b61944000937b18fe0f7c3fb8007008641e430c8ff5137740dc874465188b6180c32887ea93071bec85641938a32145c9b9819328d5259629c812b093d21de29886b110ee1fa24aac3370dc5251e16a8fba927302ec44f88cd2ac124be0c5889f06cd24ae3c884508e170e9c1158281268a1c243858c9d110e18ac9834929874e08ac14081e90e0e0e3c494889f031655a2494c38f0e0e0e9c115836726b226f2493c37526d5249604b8184923f0cb444b491b89da291a488c39d12c923ee0958b6c8ec70a3c3b14811851e2042475c003203123a60018fec9133000c44c43e5871a0f92473c5bf279914061ad850090ff000c43f48c986b2589a45bc1b72bad22860db9500858f000c163481187023692167c003059d14061b488e889fb40dc12e433f872e13f4280846722c6204419f8cc6912f31f42b546999306210232ec2af02a23f6a184c38f0c6e4dba016c911005a032e4758980805b19744648911061200b41c388fb0d3222a40f381b9116d00b6b0d86310392071412c801b0052032c01688fb0d330bb434c88de805b006c016892f254a0e8c65488e686131974464891112360c2444b8cbb1141225e44b88fa9237071c0e4834f070e26ec47d4897ab26225a47dc91b0372079c493465d8522197448848eb871e23ea468c0c51bf5197632e8974912f225c68881e711a11a660f389748cbb0e1cb0d860d01361974475868b038e07240e581c50d3224e41b648eb870e23041e383a112aa071c0e281e32202083c04b8f0e8cbb0e1c32e83091181232648888c9070e586c475862f130123ae1c3961b0c1a07240e28259015a36e44ea48c991d624440e481c51192586c12e8789071e02b44a3891f195a25c248fc947015a0a44656892a919323ac488897511920d3c49481c9038a0964056860d0c5e36e4148892a9193183404d81c90396071466889290c62247c0f3853d052224ac4938db913d602b442182590716251c69496551192543c4924cd18e0e56a2494c291053a24a248fc291123d273e18e8cd091d723ac4e78974995b14fcaad88d2939f24440e385b111ce32746568707070e273c1844cbb838e16c4656c2a72b21273e3438d8a91d72444460837505da23ac14e81c5195a273c47e88f50fbe27ac4ea4cad838e07141928201041a0cac4aa8d8f1b1a1f644a349c583ce1ce2184c5a70b3207240e282590612586a4dfc545136f157427d85789367064c0bf48e390ae238a4d2c53d1e49268e3259202931f13dc2bf469f838e1a7c4c7918303fe47da4c7c1f9042246aa4c0cd251302071c0e2898da0c2025c46049818b4216642ff88c1038a260410181f9040a025c77a4981838a071c4c090f9043a025c7744981838e025c6674941838e0714486c8bd03f2083c780465d8b4216640e381c50cba17fc4868939877a17a2486c707006b00d4011465d87120f1c4e793530b4e168432e83a1038e24bc4aa81e32366192c4d24903873233ec65a42c3863e0a8c16148fb8c5e586a47ac38f1345239e1d1803491c73e847d2826b1f45236e1ba966e91ab48048e191ff0dd605e48f448cf872e24ba465c33113c1231e2788e08912f225c45b81b71151228e29983b88e8711bc64a464186ea14f40ca458d89be355a2bec1e7138913a6b0d84970e850bbe1c181b9064a0ed2130c6a705dd079e13093e104c213a42be858d066a190418e84f106ea16642d586c7114626cc29f81e7076a3c9430687df015a1e0c0ca8121137e240c2658d1f1301228e2cc85ab0d8e0984274857d0b1a0cd4320831d09e2156c1ba8539076a1f7c3c18195024226fc45194ad1219228e130857d09d2163418e83352bb619061c9950f119d163618e93e119e20dd42c689b319760e4c1cc950f11b516361ba858d12825534ad18783068640722c6c375197656341c983992a1e232a274c5990b561634364857d04c2228c32089d5118e23546cd812109d2238cac6894691c70cb449c48d584c216342ad86cb19e1231e29f8375038a0ed465d81e71e4a1f7c12089eb11e919064ea864111470e4c1cc950f11d5190629f85990b561b241ba83b726fa1f7c6788783114516364ea8641038e09844c7834f2c26543c467857d038a1632320c261131e0d3ca87838b131a071c4c7834f2c260e2c278855b0b42166400d85ab038a00a437094f527c2) (ReplayFast.packedGroup 6 0x61a262c4c513ad1fbe04b8182898b13143f74827885e07123f7c7ef27c227023fec559134d1fbe3dd89b88faf18445b347bb879a0f4c35785370936207c44492d28ed70f341e986af0a6e4e3447047698d96145ca3544c58ed60f4c2ab83cf0db2131441387bb0ed218723ddc70513ad1dae4ab855707a60f3c1e8876913ae1c143df8827098e131409e83d107a61c143e9888d0f7e1f7c3b583770732385c37681b307691dae27d876a8edf04840bf476b92ee230c19b89248ed314fc4eb475d879a0f4c1e887050d5e4aac3eb47498abe50ea3a2c385274d06c607981b08e8754943618d2a8d7f0a7419e4651a4763cc410391aa8c7b08ac1a882af04b64be402880288c770a5464a461f8552262230ec3d107a61efa307c5471b364b4c090888d1ca6515217dc5450e5506460c882fa8c0b0dcc43d460389ca2b722dcc1572a2605f407380eb038916de6b281968b5b18c498e45abac96210a2d3c29b0e851686101820f21fd015602a8bec8b330c84a4d458581de0a1200dc01b125115f600d893889d3006c497401d803600721efc01b12f10d5e00d893a85db006c30242e1803618f2153c01b0b71086e00d891483cf006c47941cb80361612079c01b01e5072600d88dc838f006c46c41c5803623320d3c01b0c39032e00d88c480d7006c30f4041803622ba01ac01b113d00c600d86be805b006c2d64029803600c2011ca330366279200dc0230662230400d80970435008e0e381c5003617a402085a70b3200a401a802d004616dcb0d80c501961a2c31c402d805a00d40e381c5003617a402085a10b3216ac0e582df05c204e436387450bfd00d601481c7038a006c2f480410b4e16640e485ab069e0d541ab803500d60e2c1c688f70ffa025c10d863b06520f7c4a783cb20ea1d244a1406b869e0d5c01a802d926a00a400d8097065e086a014c1c7038a006c2f485a10b3200a445482a70bfd00a601188a8803723040e381c50b4201ac3018097037a072402084970f12349419a84e9063a006c014810b021a02b406883cb03ce1c1c396838d27164bec16b802d02fe069c46f860f0ca100b627489750b4201ac30184dd005207140e48041092e1e2400d80971a4a0434068831d09d20cd405683cb03ce0e349c586a705da17d4016837528c10f2e09c84f90d3d079e2cc81c70b56071436389430e92079c1e5857d0372245c792457d83ce15f435789ae8e9325c435789628c07071c0e28603005a2632301c4e912e901ae274860f00d513a602085a100460e1c274875c80d716642d587490d9201ac0e381c512e2180c4a1809711511d7602083bd00691d260e381c50e9234944c6474980d601043a2c72f12e91a7e674851f28d519460e381c508ef419c83e81fd1db901ae03583ad138a0102035c3ad00820cec17589810e5a11dc46f806a805b0a5c0164619841e3c3a106c2031df9019e4298203041e3eaa020c067004608e40e381c5005a24fc790817500810806100820d1dd1019e033860f805a0a5c4ba4067927e01040e381c502ea3c82020d00f038e0714790893f0d3e460c88b8417083210448e891ed23b201042ef87eb270a019c0b790508c071ac449a45d58db200022e4d62d22f20b92176c9751a2e233c17688c08b7715749ec45b7839207143b78022858b0b142db91a703fa3cb22dbc21703fe3c2a2d9c1e3236111de2d081c70b56072c1d4950f19dd0f862b3800487bf25c430b895a867f11bc32580df067e22da1e5c5330a7226ba1b5c4f925390d961b8890285f732fc79e42c7865627820c8ccb1197e064213dce5d231e44ac0fe8f2884ef183c714910104164592129c3311309094619688d6849b14c44e1423d8756334210dc1c7038a22f44a08d2c83eb294c02a84b080eb1fd4b1c40718a961caa036c5e500d3020499f403f822201943a0400780ca02643a44001800e00047724007807e01c486f4001807e437c4758001075e01a48438075000e439c01f90df1b0a361c13c85c9009657fc84d8f4503ba3074129824d043617cc85690c1058e0bec23b8cf304f63e9a034c03f0b66437a003d09b007e437c6c28d87043a0814108821b1dca421c83c90ad0096094c0fa4001807e437c00390b921360874102821104363b948439079215a00047a2876b0b6e180c7d34001879643a401f90df1b0a361c12881f521ce0004860840f00d10006866803f21be001c00090b880871c643ae403f807e421c1ef80431dca26f40218ee50822430401f9087000e42e4036874507963fd48748c770fd64e14b38816f06c901b6856803f210e080484d40438baa00fe0368ee5219a19440368ee527ee409c02f80072172260c7fa804301121d6c9958c7721d250cc01f8f4506c6186201fc007217210ec01f836b07c241e41d7848b05aa31e4317864280db001c85c89831fea010c6c2887f20f201b413b909b1f4e3d148668007217210ec11e8a770ed21fbc01f427780da3d146c2887f20f21dc484d90e7219a08f400390b90ce61eec4f5406d800e42e46c2887f20f216ec03a954b0bce38f41d382eb13063fd402388e90ee209dc4728411218210640a890d7204e01b44dd48e99f4e23a44ea89eb882243024ead02700ca001c85c8d8510fe41e42dd85e71c7a0bac4c18ff507ea26ec4dec41921ad26ee1b2919e91d3361443f907927ee))) (q (ReplayFast.packedGroup 6 0x32845b34347987a2bba008c3eb2a2900360568f24801323944978009116a00344bb89b90ed6275c23489891292239429983cd07a624dc35488f31086048418e8327103a255c475849a801300240c484a10e0e15240088991079e27042af84810a5210b41a384dd27be50dc45985ef00610d1e2d284a1001a25dc1ba846911ca14cc1e983d10caa0d1c2b543cf8b4a1284006897706ea11a4472853307a60f4427196550caa0d1e479884d068e0c9c46b401191ca24bc250800d12ee002423488e50a660f3c1e880112a4a252419688f309c627044d3846b269a0354a8844a1801a25dc1ba846911ca14cc1e983d113ae1c1425089910a16169649788e48943275c472892f0e0a11a4472853307a60f4432a84dd0941142e3ea84c78f02210444188d31c6615b2250c3830e0a11a4472853307a60f443ea88df0f02220c09088d325a61c5405686a70c1a3892004c00911d90d062d2884c801b00244768afb138224e423488e50a660f341e983cf07a2138c48b865480130024472855308d214cc1e983d113ae1c141c188df0a161f4c30e893f02421e2c446884309ba065c96987150ada02b471986a710e618344c88e25137100261a084c709da11a44728533001235e449f4009898e002441c8549068223942a98469129200340908d7f13220044a75932d12ee0e3c196891307322782008c46911ca1834460896313a1003641c894906f6152423488e50a660f341e983d1032a1e043c187d50fbe0d1c7278d3f2ade12a435989768013230c1d68341098e24c4472855308d214cc250873d0012032c2b6899108d6269a004c399098e122c1a084b708d223942998011001a00244208843109a4b1c3c187e725760654ab795490eee04b2461c341098e24c426e88e50aa612042a4846911ca14cc4bb872f13a223a42b688430f06065c0ca80ad024235fc25784ad13221c641f786291186244c458894704b923a647488e4926315241bd891b1291131e45a88e508d214cc26348b5929e23921a0c341126222d2475c6a70c3d22d6472894108d225dc47589c0898f24fc234893a868323942348931068225a41ba8399098e22d404b826e898f0c9c196895307ca24f21a0c93111ca154c2718469098e14cc49f83470682595442688d78fce235a3f7c4f90fdd235e234897712ae55bc46b493191ca154c23489c109c6131c3ae895691af0f944a4475d87121dfa234c8e5037225dc4cd88e50a660f341e783a52a1e270449c84e308d21b8c4ab86d91326235a234c8e513360e94a8789c109c6230c4d389390eba0e2429995130106447c06a89310e5e274432584688ebb266c1d2875d070a266c472853307a60f444eb89490e0a543c978893929411d764cd83a511ca14cc1e983d113ae1c14a8789c11272138c3ae87d311ae26e444686d925e24b4c4ab89490d4e4fb24cdc8e5036a23b249cc93911c9264e74a8e4b080e399a460c8e50a660f341e8860d0c5e23024c6c1212ca5230648980b70c5223043c348df87a60f4446f498987a60bc24c2c4f9012e0fa4212498386ea06cc0a28557147526060d983991e491a9624386a492f306cc9b84975992e53424b8c3712a91258e1e683d10a5e11c44c98aee92b70fa4957844e929f13944dc494189c6250249cc54f1271250627289aa808f02840bf8dd5008e00a2354c3cd07a614b4354894a927f0f4c1e885530ca924ee1e683cf122d20ee2a8883a927315444cd4935a9960a34ad8492f8aa2269a404c46f0ad111a61e783d108d211bc404492981d6039c01449179ad235bc2038d78898f0f4c1e784c6922b0eac07981a891d726e42a783cd07a614b449b88eb11e6210c37695f682c703ac0b148f387a60f442b588f310820d043ea49038a6234643f448f78c6e4bdc2548a5a91e70f4c1e88897068e1952475c3d3079e572c99389ca91d311bc4d348e58942272246bc3d3079e235a46fcfe50a7e51fa2bdc5450e6215ea130d2cb0f063f9413092d291bb071401483f10959236636192f6898f051465a8829098d235e30e9032919f06cc48847bba5d2532a3bbc7770295131614a837708da21a2250c8c3098a157436587bb094226fc26248cd89de53d4462c3030afd21a6325886889430f341e989d7137214dc3b588e10d5e137427088891382207c04b81590ede1282178c6b505e1183e37185d4899b0fa430786a719564abc30684cd26e522f619395da8f7722f44bb84c50f76138457d89c08f771eec4bb84c5199a275a460c803088d22f6262855d0d9626e2262c4c511d91ff6399957e8ebb14dc270875c898b1ff426284fb115e25da2b8c57100611ff646184c509f615fc2a294f513821cb44e88579134e1ff41cc88bd012e0dd44608991190e244c42d87dd0fbe4b1c3c1881d034232d40c9813d12ae26e40c2833511f62522460c375079a0f4c1e783d108da14f46b990c5217a42c43ea84090fba431c37d83b4917b22f40d98976917b131427d88af8e6215fa454c37711f9227e357937c898b13ec262889f0afe1ccc4bb489f93ae13ec44f94ad0a32153438283d307a214fc3ea888316ce183467492ad1371227e3fe870507a60f4429f83830faa220c4c88ca713a113163fe84c490f71f549e344c593ae21ec262487f812e05fa43dc53f03660ddc38283d307a21f543ee888311fa1be470b48538242) (q (ReplayFast.packedGroup 6 0x362432b865911de09f484482ad0d0a081487042ad947a01bc4e483cb1b16195c0188d891926196447783ab2c820e4c0e382ad07161f642998f9d015a237463e81390d7a0b8c18e8f2487a708ac1c58f9d04b636043468cdf03a622621e5c06f00620e2c4e485631d62384c39c88f514ee074c1e5854b017e383c28143cb871629dc47a81d30c5e588411589c919be0f9c9dd87d9284a0e4c1e9406f89e600c40378a390c620f2c67848dd8a66237251cc563139201bc018873d143f436463e89dd827251e246eca1f0ad501be2998031139212dc51e8a6921b22774678848102723fdc6ff965129e242240df88dd218622cc2ef967100de03ec3ff8fa90ec20cc48578f25007a28e4044902902de3b9a4eec9c914d243642998031000233c4240813910724f7c4ee8cad09ae05fc205952093bb590409e815f13ba59446668ce106ee1bcc51d4cf398fa4362534ca3d0062158c5348cf180622724678833518fa0cc48524cf1aca20f4e63e83d293bb15b4681884d13e22774aee8d7a94d3588439c4a3d9392158c39e8cf3219d0f4e2998a5914620dd42a883d2943f21343f3859f1461286e2f785e30845264637790e091bb17bc37084a70b4612c433284090d25140e44889b888830e5455642ff8a0624da10dc2d504b9034e2a5821a8063272429980d3143628d41bd82ff146e120427588dd1082210c963878310024b2cb298197024202b4a3c8a33085211ac9788a3f071e1524257952107ba1104306932d0062278c97c8cf0806315241c784eb0ac606240ac873d14ee00c246ec551077225cc51e8a330b0e032c51f42ff8aa234b4aa640d3939228941b880d305fe21343f3832d11fa27ca17fc5331322296451280d30ac615444e483b912e60bfc46e8d25149923764f88a4b14d20cb41cc8631001a357a17fc9c90aa225cc2c38d2913c9034e5128a59132213ac24089c90ac606242af88dd0e0e0e3c2a485291a4a034c421884d0f061f9c95e89711a3e048405484af2a42056445993df08661ae420585ef045e1b8417f818281a715241c781890aa214cc4e483b912e62924317815901a523765128a591322120429989c911ba2104421884d26661e0c3f392bd12e2347c09080d528f222cc1fa8465143e292a232c551085211ac23248dd8aa213ac24089c9077225cc50f8a69149618c42a394791abe04c405f88b30802237250fc587149926464e48991144a287c42187832a9a297a50fc551139224dc52f4991949e287caa687830fbe51744c896569a5b1e0c42189369a574bc463040d381a600c43954d2590da032c39e4587a86e161ca3c4d1fa67228c268dcc072a9a2e72143c35b2a1d034e1c783ab050e23d453b8d1701a534665e0954d18c108f6115823c9a2f01449dd4d1194be2894ac68a6c9a07154c2b68663108226a45134cfb809a015c0bf4c1d983a02fc0144cf399e611bc2358a4899e729542388a4299e3282c9b88a3499df108c20e85c107e533b61cc9656999b295c2358a4a998f154caea4b9b89ca2d725cad3d517361abc5ca4cbf86620a4419e4cbb856a16743734cb18aa22962656c50f1f5d325e5208a6d11c2297a64ac60b005931f62728a5e98f313944f44c1d983a00a263bc5310a5a2972476c8ed0ca1127e357849e83630eac0d847498f223eec25540318e0e157c24093ef0e921ae429485ef0dc200c499c84312d2d3076449944096db13946144b3782be0f524e2c15d13892b062728bf494ef18bc97c41af86fa511a0b0c2af19a103ce2af83ab035e06b40b080f2948f139455949eb8a5a14bc56049d789e637324e4c1b513912756194942293a314c42a8864b0ad2596497a49c9934e27ca4e2c15300512706200841c937b211419785f922ad26ee526846b14b126e6279802907be53da4d7c55108d6535a4d5c07d0051269e57d899b8372290230cc6192201264e1f484f5083926461a195a29133226414248279abe33a434f963d104d26262728b368b6f0dd42db4287a5ee23d41c7862d25f201441438fba85d3052c174801292ef192c9e84969909a1f9cad349638c9633b24abd3090569254e15183232b45253e1bd819692931654a1349418b964c4249fc07302cd24f666f9362927713eca564939815a36ba439c39710e51d962a98764926314c42b69323299524be27c84cc922f1e0c96249138bf20cbc38148f3a0fe459c85348ed843e529a475c3810b4923a61ca8bdc8e131c249ac48e5823e00a201fc39915c90026004803e800f0024003458980121622355c0090d55237e004933a80270024009474d80121d323a0c0090e81163e004858e8e8f00243a348d7a8de00a2461d2c726e2306a0c8c19119610a1e1d581890c620e2c1158c931f3a340c64e80c7038e367c14348c1883617bc67a449b87ba126a45ac6311abd21ce1ca8b548fa70e5c5be4777aa6200023b5c55118911d962a88ace84a31ac41284753855207ca359c35103e51aa6a7481ef00fe519a32ac3ab184e06b40a780f28c7b072431e461d8ab2192c06f93710ea633b22d2d2b1264624da285c295072e4db219fc295067d128603280d7079f1e0c96583ce88d34dc496383eb8fba210444183b511761be468643d3864e225a1e8c399051a583c4bc43cf80120e0c29f8fe5032e329c088803d0ec907d60eb915b03e90f3629f87811106) (ReplayFast.packedGroup 6 0xd644be476b8a9e1daa1e6c7dd079a4f8a6e5c3991595371e14c95ac8b534d1401a838f261216a26c2c615053636126e1d62b077136fe2cf8b0085cf01041734dbb8aa22ff26dcc843132136de01a8a769b0b0dccae183451b0936b633b83ae9b1f0e9c9d3426d8a5e363c1364ad188d62b426d3c0e901da00a26d2c86b295d367e2388615295d131e1c1852f098d2b462388ad08fb70dfc05b86150fb5366e05b842908d61ac49f247db88e214143d694d08e4b0e6c0f195be8a0b14bc41087db0a090d8e39783890e4a18bc12f836304b5365e14592089b2b11ac5694d8f88d62b526c6c61718e5361e2a88b349b0b18a405b8d969b070a2cad64d81827a599a6bfca53228212b26bec35b1201274614989d09af72b1c2378abe9af3037c6104d7594da532c5034d738aa22034424426d92a615b20eac62b03a909a6134826d1f9609ac7e24a1f943e13426b7c62913f926462a8884884d3477c8ce82691fb1260e00a899087a306cc1e8433f836e0cfa4b9c39d1305256e2a3895a8e870e343a1463b836618ea424c52f12e5019e03388489adb35bc71846998cf21a624e5c4df13951d161d087448d7f0cc435f44418732110253bc38f14ed35ae0188a64859f501411583a306ce0e1c167426f837209ba51dc3991475359e1c196769aa306dcb3c4cdb993a336a177c39505dd0b861c582e09a230e3c317872a99770e5c1cc8a8a995303040864af38a622bca5dcc0df2aa92bce1bb889694270e5c5b549d38a660dd444b427384e6117c13849c993922fbc2358bf8939311bc2388be692a7154456a4709872e1c2249ec55115a10936308824c886708b411784328ef32f2ca658afe80271de40094935873e0f4a38fc62916351c2614686170499196e42187830cb5198618e89168b5b0e5c2d6465b8c522bca2d6c28d27c50f9e30a83e68a470dcc4e9443186ee24d21f3c28f0cfd08d65a586111699031e2188234817f58940cb403180621984a1e80310cc20e8c115838707ce2bec32d85ad0c6202fc64e825b2a4e1a24063833705621d9c9b190971e0d0ac611582b0818f2bec2d6822b0746549c06380bf138a0e1c318825b193a537c384939703ba1e442ca8d1f0a451c263448659070e08ac318825b29be1d9c71e87910fea107a32dc0310cc2537c1f3872f074608ac1c389c90c7a196c19b815f0e1232240e48c9d0e3e096c1b6876717720c2c3c88d11090213b47d9465b80620f9c330863d15f6537c1d1822b070e196c9cb95bb19520db415a85950b3a1ef61158cbb1a45196e018866107ce18f4a6f83a304560e1c9df86590d0e196c98e825b00a256e4a1243e78062198443286610062158c6a880310cc2537c57d83e72b7624f444c43e787460e1c9df8767260e4c243de85a907ce0e8c1158387263a3274ac795b48c7b026c31e83668cc3254c33089dd137600c44e48afb2c8214cc6b5856c8cc32724018866112a626b457d8a6d144a4b645094d53942e27cc06f8a5898ef354c3324917a596245a4a9c03118ee248c0188c7713920e1c88f8a5f144a254c5184c778062198457d872f1392590463b8c7d1ad9356e9638a139426285a4dccb2f251d19860188afb139203ec33084ed1ab626e419b8e311acd19864e4803115f631f429986609ae30e0c2a985a49adf27b4a0f830509ad27be02683f28cc303f4b208a170ad6210496389ef0526198452c4d6d8ad635ae50b8841258e284e52c937113e5245ea1f891693df2954509937113dd35a650b829314d5359e4e480fd11c6285a6b2d54d13bd356e50b8a6b14b227cc30e8a4c9ab31fd42f3841e9aab34942ff4d53845e3552291c22b26020ad46a9852306d9354e27984d4856307a4158826306d93546a6f822b2b321cd265dc1dd0d0e096a644c1eb1911264600c8cba8e3f08ac1c389908c4b1c7c31291548cb70e8c115838728160db432d8687193918f630683e685630ac40f5863c9a8b1ad456d49b9a8f204dc09889b9003e3072167c2cf04b134fe6b683329a7b16f4aab4d2587fe178c26b4d1f8a1a4fe2636cc6d03b9345e1b0811f112513f631b84fd25ed340e211841d0b821e7226cc5e309b133ce2ca930c99e30ce4ab14c938d62250a644c6dd062d29a62f784a6947b013402484ac94730d8411783150db600b250fd3c109a50216200808493234c7468b825a92af559412f491b800a246c79181fd230d246e109966a91df43ac47782091cb123be83881fb210123b602696428ca319444768f290416463a46ec00511ba08540fd919a91bb48840ff9186913308ac1c394452639221e2c88fb08f2f1e3c963878325962104b3a4671a7861a6493c867125051a66336867724f51a360c587968caf453c12e450387460e1c9df87670a064c24983940b110d140e1d1822b284a4efc010895689d71f244264031806229021e9c0df198d0f2e2728c06855b555406f8a3484fb1a641dc406f8a92246a018c3cb00de00c44e484f3143d01be018806f13920f2c6c58d89147a09f415684eb21b20f4c66f86d5127a0a1481d85f10bf6264400043d3855a00c44e4806f0796362c6c487d9147a0e2c09c827d07a618bc306932103a603cc28183990cae072446486bd05c60c746448a6c8caf17ec349450393e21104af842ad879627242798cf284fb0f2c4e4806f147a42740188c931b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114422983f1085e00a20f0c1b31a160e6414d827727c61f7496381a303421f7c3c181e10bee09941ba89c700de316c29c8195032e0444094800707320a6c1d683450a964f8c3ee92c703461f8c435838d0e7a4cb4306845e84ef07841d683451776152c14d827718b613b424081cf1afe0eb439e907a83c317dc1cc83ad068a152c14d864d03c24f8c3ee92c7034204f46328cb517be0e9c19a82a907aa3f0c9d8822183d650220f0c5f7075a0d145dd829b06ea09dc62d8221074e0e641d693e3065a1f8c3f08a3b0f461d440f04277873239520f0c73d0c920782110cc6517760d945ef41e1827a152c63281c3039e1a9c11082250e461c9c0f080870c660d341a8831b1e9a09da2fbc1b30bee2e02174c12505d1193e0d092c70fba598a326c5570ab2310a324c5f5130917de3b18c4a8b1f18cc069457d97760afc573431f970206cc1cc8375189625e496382f78fba1922163cbbb2c42316a15fc33507521d4a152c4c910525712143c0971a8d09264ec8a86824f0adc1248b99013e0d14152812684eb1f0c15f874a844f31b434741279a120dc41c7862f15ce2f7c5c082a3050e316c2a48e07044e0d6c14882752a1e049a15fc2271bd90a1e7268e1f015a3194143825e854b34241b8862f033606cc4d28a87015a1f7c12e87830f860734aa68bdf18b6565c2a486a71a2109261a2809f04920dc415b838f0c5e2e04573839702c61e7c0ab95192a260ea419685170a1a319406a80e71a221a9ca9d8291044e0d8444287dd0fbe1f843d8881d0ea209c447d81e118b60c6c2be81c51b461b4c12e93570dfe137425642498366066c1b88b81065a2a1c3ee92c712f2312a0f9c53502560afa04fcb47013e07cc12482a517762f7c1938bdf016e2b9c36a8a1d0756374414b86e32a62053c0aa83610462471c7b28e47005205cc3a1900d00a647ac62d8493239d0a965ef8327054909265a382b717320cec1248bdf15ce1b5414b957a8493066c12442a58732163a124d5c115ce06cc16341f3813e020cae08b4715ce06cc465409f9702027c0f98bbb168e02dc29e828d17be0e5c1938a1503662b9c0f1824884eb078c3a587b30f9a09c4a1180d52a2254c2124c327071a08a41468373072e148c3ee87df0fc21ec43e587830f4e1d4413881990492091406a81210c1a0734a88952518ca54c462d95a11a4e0bda0f9cb47013e2f7c18f8229051a02dc1b8867c83cb07140bf4127aa621b8c705409f813e2d1c5dd82a9066a049c0918ae6824f25d4625409f813e2d1a091c3a903e5027e1cb828d1c2a06cc5738c4b0852544c06a89c7016e08a414683750a7a0e5c19681cf048a1e943d487ad0f62027c3d087c5077609d413881990c9a193c0f2812702460a943a385f70eb6022411246ab84520a341b8832d0cfb148c3ef87a7039e09122c7c1b313c10d161a28c3288bf17e4a57845f0cf90a9646f858f0d560a941604ca78456329a72cc0bb006a271404581849caf073c88845b78a7a16da72ac37506550d161a28c129ca7219c2f64e5186f655e2727c37b24b61ad4ac34b2398121cee92d946311f51316a8b935a868b0d1439d8c7118de13141158b2315ce329e04183ab1ba12c8e1bb8ca7111e1f9c0d98950934703a401444c598e231bc5c084c518951cee1a2863f164631bc39d8b47053647f22d4c08b00510d16637834513461cf47278ae7143a0eac077814f02aa16a2727c1b3053a42724d1cb81052a1cf462580fd13453936161931b24b537b61c78dec9c3f1b64a1594c10585384636c84c909c22094a5a4d278542349a161c12b05850d161a28c6e92eb06cca978978868b312c4ba8b470a7a11b4214829b0c2a02dc70884450366201c3f387af2a560d1457380831c3e2f7a724c7e70c0b0cb4302497588da10a45c08b4706e6185429e80b712ea11124aec32d12b9391e097813500510b0e35a82c29c870a74ad34681827a398a324c29106620ec2323c5f90d02191c0e1458b8bf2070c2c586478c92191c3554e3f8536285271dc32713c1383e2fc8e0e9c731a9c0e14e37864e25ca543c8fd076a0e5c5434e3588fe138417841c38e0612fc37e4013802604b20e0c1c10386043a717ce2f021938ce09092ce9c5f591c05080fe893f11fc24f487b88fe21ea716c1d3005138ae14b8331076538a637192009c4f1b649004e25903a23ea711c55529f1387e19386049c3b0cbca674e198a8212ba70bc03504b9261e1c189869c2b0cb450a432baa9a0caca0846cd872e0c7c15186cd19f9384629e8615016e18a48af89b09c1f19f421e85ec9c1b00d40834e0980024bcc86a86ef21b9381e1c7872b2a4a54ea33bd08b215219dc8534b7186022dc42499049097e473a0b0c22b074e05824cec5f9133923e647c84249c0b46e48dd843b1eb9380e32190e29bfb04442c448a9863a22a26fdc39513a521de36c88769bf314c4ac440cd88de03324b0c39d0db225826fac231005133f61b9839719f910de4418437111137c614b8a7e9bdb096caae872a9bd3152430687191bd2523a622c46b188937a61ee84b2962f2c6405c8b16988b11c4622493588d624d26f2c2311b1d378658585ad16b137764248c489bb71c1c3ec82e10a2a383a6ecc62913f1375e532860f8c1e28c26d2cda5108d374e3078aac9ba303bca168a1c9b9f1b8c2ea8bcc9b9b) (ReplayFast.packedGroup 6 0x27c0628637071e4be40068c6f18262e0407e87630efe4a6412481f127fa0a4c8be40d3801a049c06995711825034e093809f194e034c1a28afb17be31bc5c0953105261ea2093c00d013e049c60981d98e5e0f246be8362824f034c1a28c6f024e537c0ec4127813e2b9c09380bb015a30cc29e8c3118de2f7c1c78bbb06f60a8c1918e4f18b61524163872b1896342c1b38b810ec603f406f879512c6319440584ed0f0609d40cc8d150242375407f4367845654ea163c09f17760c8c05682a31c9e316c1bd80c1017630cc29e8c6f0c1a312c4d88801100e1f343c58cc10332319409089c5056313b443f4127813e31bc0938249859e076619c8b81052620a2093c09f06ce049c11583a31132334400c8983056a4c242d84127970230cc6378c4b1a161d8c21480df08da119c9998e5281a7027c006838f0efe304a006c00d01a6027c09380c50c6e0ac44688a5b03b21e42093c09f001a034c1d683450c5e30cc5ef8ca7189614f4093832717760b1cb1081d90176030418f824906cb5444448892884932f7c37195310492319218fc1cb0a1e14340d681ab06b203ac49481e7023d092604f862f075e30cc214838f1a2224cc35395a110ea388c72584391d05076604f8ca717022f7c1c7825d04be074c1ad822d27fa072ca87829103521b8ca9894e92301003606983ad013e0e3c00680c50c6e4be45738bdf18962e04193836506ea0922006c0d3154e0eb404f834515ce30cc1b28bdf0a7a0c7c193800d14ed034e0ec809f01a6031431b8daf0f3d034e0ec819b075a020c0698c3283b30dd41d6809f071e0764062863725f22b9c1b28b8118960cc412442b1813e21b41d6873c84e31afc198899c83bf25e414a8d6083b30eb41a281d906ca077a0ecc31f03b1077e04f838f0e0e23d400d8a771bb60e9cab180e902020ac41ec41d9875a2b14069c1270af9027e5a380d303b2077c1c6809f27161a9c316952510be316c60982e72afa2f7c19388c90fba1f843d887512b42319436a95111702035413848c983b2027c42f8c132afa1ece1b98e2a81a7027c06981d910be0d9660981b315cd034e0ec81df071a027c42f8c1301a60b9cabe8bdf06ca167ca8880250fba03545c087b104e308a414693fd04e1034e0ef838d03b2027c316952518b614e442f8c130a964e2c35d86c115ce57043d98bdf064e167c79287dd015a4b1c2298c4b1a1610b41e881a301a62e0406a81c72c2a0a123d9c1df071a076404f8ae70c5a549462d853910be304c9c586a705520cd43d98c651122057c46480ad054e5874a5e878317021f7c2d648c990be304c316854b08a6312c21683d101a632245c047b3ab822b9c270847f066214e4792960b015a1f7c228881d0935027e0ef809f03b20bd6397892285cf0aa4a89815702c60cd40738e47048d09de1c688c905cd091ea6e817c83e70e3412341df968e2eec0f9854903b2077cab8872f07120f24952877f29aa0c741bc8bdf15ce2e049fe82a30452360c0e7828b1b260bd20efcc1304ee076404f862d17320cec0ef8b2484ef07cc0ec827702ae058c1a6809f0a921eca0efc1df2b6d24e6b2380d1038a377a195c0e92a3d09de19581d903e60de42a48c1315ce2e0404f95c1065a06cc1d3862d039e0a5c1d887dd0fbe4b1c3d38d0b0346068406a813d069a09dc04581e9020e0a040568df68f830d4467c434d855e04c4a39432b98262b9c19681b3069a33f20f9c1d906561cbc1c483c910be1dfc18e81f3177514863a587cd13a907ce1bc8bdf18b630cc15181cf03e50cae5dd8c1312ea0cac3e081d917be316c5c0809f1c9a148431689388f830cac5cc82292afa0de40ec8bdf18b6027c1518e4d058618b405687c108a2043c19d81df039e3662195cbbb065625d40418b8092eb304c5738c5b03661d0a355c1b31c690cae0ec832b0f3e546404f862d1b5e02b4355897486574b7c1bc8c1315ce316c14681b3065525d65918c008f9f078c1459180813f304c04f8c328f6718b413b47ad851a2e023bbc45103be341213bc2a704ed0d369d087dc83b331bc0ec8b4683c3178c24b41d9853207843bb838926a6537c5dd81cf0bf20764625834d0f5a44c4887866b00091eb63d691ef22b64e021a6c1cf05320d343e785bd092e025c9a385e519ae116c88341d98bf22eec14c81d922621eca0ecc7ad03b247c23bbcb47170207843bb8339205e0a3c414cbdf0bf23a8c1948de68eef2d1c3bb8b808f532bec07e87631c511dde5dd81e110520cdc1c480fd0ec61ddc8ad834d00e21ea2319c5f9065e18ca414cb471776073c2fc832f01fa1d8c91a9131224916162ec93f70b091ece2ec87768f5b1f3c5dd47a9851e08a499a8e0117762f7c6198379054602dc30a8fc08f4b04ac35a946511f51e861bf94e68eef0a6472b47639cde2e020ecd30703b11d4e27c8caa8e871ad4095954d2636538a319d1bf2262440a0f0cc1318de2d1c1d683450c660784391c0ef143a1bfe0aa814f054e192233ec38d225d11560ef834d08a9192604b81048c6718cc1ba8def053619243ee87b117022f7c625864b0e4918ce1ba81e1075218cc19a87528c67544c06a8633065a2eea319c29b0c9218cc3ee4649910a2e02319c29b0f622e04625839712ed07860f08ae68bef13e41f4951488bf23eca4e8e5086cb1b8c3bb8bde84ef)) (q (ReplayFast.packedGroup 6 0x91c045809106c251044844a1580662854542c1b503722a1250aca15170a219c2718b7c90cf01bc4334a15806628545454aa7807a004a50acb63130b154c1cc887a85d3065401e82e892ef138c5af489f8ac619f243ed3690d7d21ee19889d290cf13945bb471787d2357c38b945290a300c481789c08293354caaa4033806605245a7931716c520062fc83290ad21f3ea5887008d470a3c4bb45af8b3a551a0a4c1490d4616bc07e8afb174a2efc5db864b0f9e2bf41c3877f171e1b8c1498e268f9f2e945df864b08de154457d8bb709c617b4433886f0f62201439280d52a262e3a3dfc2931b391a8e351814900661efc30b8b9d15f60e1c3bf86a90dc62edc5d28ba3171e11ac36c81e323411efe2d78afb074a052457e87bf0d670cdc359877e8f7f2edc3718b8f0db22e3c35487ce8f73022c075810a8d47052451242b58d460ad22d7c14900662e72284ce8d28cd126e1f78bfe88fb11ac2d7444d86525232213d1630a1240fa139c86310a105260198985262e0afc5e6856317fa05243718c0f0db209cc39e8c1701fa227a139c2bf179a052460786d909c61b8c5fe8dbb0a66158c213846b17e6285458d8273180e249c27c8739254109ce1bf8bcd0db211341c6938b0d4e08a41cd81e306520a2cad0827308b31ee443e444d88fe1ce460c8ec3255a21ec44184592ba1109e5e686d909c614cc2b185691082210c400881d2596109c6038139154e2fcc2148e8325161efc39c847d1bd25492213c4e30a6611fc9568c19071a3a0c711842708522fcc316854b2716126c2264aa7924e1ce4945498580664c5c520495b8db228c2402c821100a4b042b447798ef22f0a292c64b17f912ce2a38ce907d2357c28f8e33096508de292823692b34b2c3c1838311a63f9438a80ad024218344ac48b5818a22d2472c0ad1abd032e26e84cc8067032c0198b4e8197032c0198ba5133a2efa0b6c3271309032e01988e501962e94148895a8197185c5d280cb15fa15441cb828d1472138c5db40cb8c2e2e940b68bc101962bf42a88397051a28e452dc4e5175d05b65d28afd051a05b24cec55106ea06e4299899c92b71544299839714b611ac5d1416d8aa20dd40dc8533072e28e41db816d09ba1f7c6b386a70f06065c5d780ad12b500ce472803303720afcb2889c102b2271c1b284dd012204d45b9817d0aa20c744e949c18dc600045ac86d916f923863c192cb138100ce01988e4913f192c95a403380660afc29981b902921b8c000889f18d22f742cf87e510420ee4624489f83720e5c2a784e30db2232414a8be2829313cc4e34033857e00cc0a441a9852248220a4c39703720524371800105ce30bc3cd838b113e18bc0d480ad052216da44fc1b9075a158c39c829121391e6e5a086d916150b9e61686d917a105260dc839706ca05644e3879b012204d426e817d063a274c2a88d87185e3082019ca15072e06e4019838d0c5a0b9ca9281490dc643dc000889f0a9e1b64464828d1615227e0dc8397168231241468551119105261b2809101860432019ca15037214cc1cb83ad0ac61ce4019814921ee227c2a7896d1192210c14692cb169a238459d489f872e2d046358c57051a227a0a4c1b9075a158c39c8149037f13e486c414989ba13345534033837228540cd84b706ca54440ac89c72a3200cc0488135018640a426e817d1dce3fdc7a3811100be0c74a74814913a642243be8d87037e02bc3a34aa789c631aa543c46b0ad11a56318967b26f21a54117940294b706e4b1a4a39837223223cdc38b06ca543c06081d30f352856062838b0c6206a24ecc3750a6616dc4e1843d26d9271e1b2813506ca0564048817e91cb239450b49c1994237e2472c8e51449261636c8d4891cb23944c281b9006229942999655136321343f38cbe933b11bc28549858372258e1cb83ad12c632c44bad5c91191258e27184e514ca01bc52f492b89c6299233ec54b0c6e19f2493c38d0d8654dc41c449b8d4e126a472c1b914da0e5c4938d6b05222392493c3ad2b9229b41bb8533075a0e5c1db816d0fbe1f9435392cb104259544938a6491cb153c1bb853311c9249e64b8d75027212042768da11499248e2b18e1a91cb138c9b548d1922e210a464c533124d185e06286311256234215cc53f0e0a0de405b824b2996220c446810f07760ae21abc357069a0a9a125c617016e092ca6546b7812205d44724455a7b61152144d3650d6e04ac144482984163eaa405c1512b0512861cc81b324fe1f743ef92c7034612840d047cd873206cc29f965a842b085477c9161041643f23d4c41f115a520a2d4c019002a059a10ac21503fe085c7864215a35207f479742098b52082410a81fb234d08268ae820921f516a6919912303fe462a00bc01718f5024e04985a88f2b0c241ad838f07811d8e1c780c50c6e4be49bc822d011b0434084808d01fd15f60608ce6829b053418844998e0e006c3ec80ed09d1119e233829d05222dfa233cb6105263042069c60d01a50d9e04584f313810d8e0cc8121068b025c0be41ed86b60cd40af8891093228e40f68892858f061416b817e8353097412f81d306b608b40e581ad0352145c0758e471a2d09d600d80ed1b6e13a40b0424982b6054401a41278b224c1c69140d38d4e548a04fc5491c0d003600680d3013e217c609409f81a6) (q (ReplayFast.packedGroup 6 0x258c4cc856e83ab303c042c24d036a075412680130e02158c04287390d2a13f40f68995827213b46ff41ed93ae07b249ec0df14ad1a561c586951ad513f629984fd13ba14cc1ba839f0aa624f40d19371257627443ef84e50f0626544338c3e927b0dd41cf8553258e1f742d683eb09ca2ce22bec4e513fd13f60f684810a8e13b41ba8553114215ac36880df10860a344c38b3283db0e7c2a98533119222842b5828d01be210c5998d13165502162b1838d0c5a249c9c586c1112214cc49e84dd13ae35ac9bc80c504ba15f4449822d03da13f471882d5138a022caef808493af266431849d18b5a36fa4ccd371258e1f742d684e5167524f645080d5127a258c062864892c7154c2b5884d0fce16b4450895f81be2cd249ec03112c518c62728c4083ab09340098701127a27740ea42ad873e227a0eac5630e722244156895f071618c49bc80c50afa224cb3d81d503da450c4eb495f980e154cb1285a518310ab66038c0509ca0ab249ec39f0ac6249c603852d09ca227eaaa886981be2ff2340c533073e154caaa856b1aae037c4218bfb12be1e0cb128866855b0e7c156424d80261c04019824c8c770314367424d95ca2af40dc89dd0c762af412685ed872e17b2330c38129fa169231dcabd03722af429983970c5a54942f6c95315ba0dd42728331112d0f6e1ee931e87a70244014433f81be2952174c4711af50936298852d15b502e6441888d258e0eec0d086811fc9004e3808033002606e405c81b5157102e605c81b5156902e605c824d036a159c2b18abb148e0e0c4ee83db15620a4c434424d836a2aec55882e913a102e603780b9036a291a05cc1b529fa14cc55882e90c9615a4423886b0bd9004e0098c690e02093400980b9052a0cfc1cf855307a614cc1ba88db076e1f743ef92c70f06068c95d961d01ae036c088803d0ade122c096877513321d022b7c4e518750f4e49e80b9981614cc13e8bf680271c04126889f0172004c1e98c4f06ea14cc1cf855326e2037c3c792c7116e1e0c23592bd02420fac2b78587a8f230d22b7c4e518bd0f4e1cf85530a662324450828d01be31343308b3080270e7c2a9833f052a24f429983750c76236c1db84710fba1f7c963878303464aecb0e80d701b6044401e812109ca04b400987750e8251e44bd40b98e020e7c2a980b9182a14c41c185a51806161c4e483d317f102e62a987010ade14cc13e8bfb0706139405c8bf50b0e2f9a2b7c701073e154c2b785331aae55542b5806501ae210c9658bfb12be20d41e7489f849a1c0444f89f5141213940378c5e941314cc45080df189d27d6380893d052a0cfc1cf85530a660dd446d83b70fba1f7c963878303464aecb0e80d701b6044401e806f09ca004e4ca8012927b0a541cf891d8aa6232244fc24d0e02227c48e84e500de300a48ec533073e555406f8bf8913f1c0444f824c921309f45fe489f8a66227c13e806f1581227e5fe856fa6e211bca84424d80661c041268ae1156a2674567424d80661c042b78abd15d20e5c14a889f1212267455f824d15a5242626e8295072e247424088db024251aa44fc5630e7e214627990d88adf00cc38088bb15d201bc48e8851052a0e5c4ce8375157e0edc238856e90a3227c1cb806f10a2242456c84e5127a28e2484c06f12122476272899d15992426428839711a3254c46448bb80662af2428c851052a0a3453f485195720a3c53a42e9957211bc55840dd852e1b4206cc3750a660e642a984e5126e049445088971aae210c06e80d9064e1e0c17481968e0308ec5a746cf812e04322c4c8b1012e04846c0818485e7048448442df8716234445d41258a660e642a9884110864b1c3c192bb03464af4b0e8129024a001a11dc0330e02162419c838505e614c40198a8b0aa608ec4288139123a1dfc95f835907260b7c17189c103a61a9c44884ed1cb20604531813d0c1a1b3c0d0491d867204e41c2902f257e27041ac84ed29ba213a428c553070616945bb474b8ac6539211dc58910a200cc179858913ea2a2c48e8339070a132c11d84e314ca2774506423b8702154c29887050ad6210c3c192cb12fa065c38a82a1055208ec504839d0e9524764fa85530702169450848f389e622c22c4c033150a00cc1798a8b0aa623cc1cc837707d6169496392bb027a247426e84e316ee04e42c487ef12ef025c18e826e923351bc09c87ef012e35b448c45898aa60ddc2d2839907d64b1c95d81a316ee04e46b58a651bfe2774ae78589019e37cc79d491d85e60ddc2a9839907d64b1c95d81a30b4a14c4382856b10861e0c24a886691e700cc1798a8b0aa623cc26e84e3173625dc09c889113ba2d6c26584c715da4b1c6b58097123a0cd40af87ee923b2d44718839d0342068c09e80d51233021470648f3923200cc1798a8b0aa614c42b588430f064b2c1c18197032a4b4c95686a716ba23cc1c593ed16a20e746ab88672aa923ce5ae8121015a0e0c2988aed09961c5c5ad466187160e642a985310ad6274c330884290cf01946fe81948b1301941bb8b53123a552409f87df0f061622179c033142a0bcc380c1b515150bce5458b8505e6138c272886716ea0f944e042f385ea14cc2a9856b108a1d4442092c706720e143bf92bf072606845c18b590bf20ca447982f30e01242619c83850342068c09e80d502fa) (ReplayFast.packedGroup 6 0x42bc10c909c80334f7473b807f02ce1b9c00c8f9e85bf0b7c51f4765873a1de22c2c4f3226a107a078c0f10b0a03be50e8155029e020c07783ab01221d922c2c0f101de042a18cca1d01de0eac08187650b0a162418c40f18756274415481570b2e0cd47c98fdb03d6543c3cf95130a2e03c4723817d023e2454025940905c9275e2798095030527461d5950f1bad1c7e38f8bf2939f14b44e5847f283926c66ec8a3293331394588466194ea1984559497b95ba4eb4541433f8c1a0cfa4bac55114f1228e4518bc492c71c2457f496191f210942ff85bf0b7a32aa217c23101d210bc05e80aa927b024c085810d01da0a9a48ec7f51c7a24662f884d68b1f16442c9858e855b0ab44f848f384e639da475c48300d5238eaa1884291871a7489a4863884610943fa8a531de512d603f84b4902358446a047abac9a234c59c47659bea50923a5d0590986497a13dc65110c609ea384c37f0a6606522c4d4010b120a12360c8d32c9a28122f5c38d0c5a4e2c36086bb038e188c142868f0bce01022c4c28126124c1c2f585008acb08ac1c58b6489ff08c4a2044b394d611bc52c447d996a05149638841266e595427f856512c10cfe35384b283cf138c12640858066075423e82f303aa02141c28033067e35ac17a83390a6659141e08c6b06b20e4c572897d0f1e210c0d081a30ad604f406a84dd030a04240c0808b0176079a19fc2f303aa02141c2803306720bd453292bf18d659141ac839315ca2d04265897d185a1e3c0d081a3027a0354123812f067d0bce0ea803305e611f60da8ae485e71c04019808503aa2b942b182f306720f2439a8d6b257e0d6c1848c69185a187462442f38066075457282f318d2154c1a38b4085e700cc380808503aa2b946168339073e154c23e8a650a661c2459e8c6705e615ac26e85888e1314cc13e8b2d08fa29942998339073e154c1c282f30e1215ac26e84e5012e213c62a447d8e962cf4299847c8e970e7c2a9853314ca0bcc2b58deb21ed1c261bf8229073e1c1441a88831116223408787ab07760a844088e9d032911f613e8b2c83ab0214380803303aa1c243b281b5067200cc0f6874b05ea254c5758add08fa2b523b2c1b506720e143bf86d101fa2ba455682930652470a384c08503aa0ce4297870100661d94384839f05ea24d42a98c510706131c2d292c7188206842768139197911a62348b4c901b132c3148d2d14b91c2619c838505ea4afc1ac8aeb15aa1c244c847658e021d9404281d50a5e24d41c2877f101a11c4627480d873e331c06a80fd11c613cc718479589ba24923b2c0850e0200cc19c83850efe2ba455682931ff507563b281b5010a13f40ea474b827223ca19fc10b0212022c15341d583aa1c043b28085149a277442f833e88d311a459d433f8a6631f419f463189ca318219fc39f2aaa037c49e8d71149d075604287650e0207543a5833f0a6630dc13e8c20867f0ce43ca806f0a660cfc62f84e5073e154caaa856b01be0bcc598433f80de14cc13e863104fa0e7c2a9856b166a0bce421878310824b1c1bf964d032a02b417941d58eca1c040ea8533149209f452141d58e021d9440689dd0a66230c1cf855311d60cfc0d181d514d923ae13e8a58901b1d94019870100de14cc40684e51187317c13e8a4e916b555406f8c50901b0e7c0a44765810a00cc4f984fd867213f2384c97d108513f627984fc8da32b543258ae889fb23cc04b86cf02160bde00e8184855b276c4f4964111d507b601989f2810b07b400987010066021415682f709fa06dc29789350aa60e5c623829113b113f60db852f126a13f4b10856f101913f60db852f126a30bc59642f783720e5c17b8ae30e1229f427e8991159d0bde1cb852f06ea30bc53e96212c1a0a443b2936a855b00cc0f68ab5036a07b4380808500662ad4297893517ed02160f6808500261c040198ac317d6154c1cf81b706ea0ab461588c307d50ab61ba8533055a2c84b108c2309ca0a4436842ad87a2306a0f6c1ed055a1c0417b88b51ad60e7c48bc3751177025c198826e916b06dc2978935185e2cd2406c1b70aa626c42b54797836e0e7c2a9897485ef07b41568701010a22d43cb88bb1ad60e7c0db837505ee4b1c27681b7073e154c0d1880d257522ee3cb848b0a660dd40db8701073e154c45d92c703464aec9b88375183e25ec58e886725d616b245dc7dd0b5a0fac59347978f2e1c0245ac06f0f2f14cc5b681b7073e35e4aaa47639496169452242ad83da06d404282ad00de57940f68bf30e021e5c3b1806f0d2a13b41cf8553098e4b1c0d181a1101b035409e89188f2f1d8c49a84cb161d1d8e49a806f17f51a560188a3f099627e22f6c3830aa655546ab856b101a219a156c1ed036a021438082ad03d911a61c185a4855b58641e582ac85bf27e44758a3683db22ec0dc80330e02021445d81ed05be11a41cb826d09fb0e2c1bb8843109a273c48b44698e122a0a16fc08500662b2a126c9d3063a0b7a0f6caeb037201bc4f585ec83ab0e0c3cb4085810a093400987010066075453281ed08d206dc27e80cb0a6606dc1cf8553123a5554579828d01be0c7416f8b2c89fb311c1e888b5167d11a629981b7073e154c27e83770d2a11a42b74695836e0e7c148891c89fb0e7c62a8c4709ca2ee20f6c56314ca249c3b181b70a66)))) (q (q (ReplayFast.packedGroup 6 0x114c02085e509b107ae07881eb06220f54b22856b079f210c3c1862915950c462208aad1c762b2a0f5c0f1071a1c1c316858f27161aec0e3862300820f3cb22856b0622210c15483351f2609cc4ec817703d61e0c32e964d26ae19121e7c38d2716163c35d81c70c4601044a983cf06230f0c2208a9d13a509de1e18abc81cb03c406e860304ee0eb407880dd008a0e3438385630e7a0c4455682a9066a0e9c1398c9f13b205dc9dc86bb07aa10ac0f58d8901c910ae15483351f260e9c189865d28be00a4025865087ab0e3419a870704e60aa44ec8f931122057c4eb802886230e54574829b11a109de06e812581e2537c55e40dd86fe049406e83991176297a094c5330aa615ac45088411086035496387830c5204a465a8c2c81bb0374092422185520e9c64f83d504420c42094c5eb17a10496022812502520f0c6034129808a04941e183cb0a660f0c2a9838d0ad6210c3c1964d2c661c7c09480ad024218b42c7854b2716035422884530d4e1aecaaa83dd14a610b40e3839d139e09dc5e68c0f079f1b7459b43c3871a0ce41e141298bd61c7a092c12504ca0adc0948c5f01c714cc1cc85530536598c2d388db0fba1f7c96387832576068cb268065022202cc057812d01c61db43ba4129824a0376272853301b9049609294df180d0496272812529be305a092c5330aa615ac4218783108e21ac022838d0ac6537c39e871f0e521834a5780b988de2ff2055cccb2c99011607880b9015629ec0788044815702e4055400987320e0c38285530ad622846ab884300ca1e0c9658495032a065c43387130e2a049409480990b6a123c00483cf191a215421584290c3513fea6f8998817313fc05c80f10afa18c456e8d131086254c4a54631a9be15f427f80f10cc115f627f80f115d513fe05c84ff29be14cc1bf85530ad6210c3c192cb0e2a328449144ff8a6602e425a80dd86fe037225ad4df183102e605c80f10c0502e6318837f29be31f41e583990aa6137404b826f063a02e437c92d2855b154c2b588430e0a0e0c2d284950bd909ee53d804595020e0c4ba85a4803300640228707071a0ab413d806f1bad09ee63e8019008a03c413d89f30a661c1c1c682ad0aa615ac4228751140e210c3c18339078618a4384812114622934535858f2cc244646d4427b8a6600640228707071a0ab4078885104f612dc2a9856b109a1f9c13284b50b3e290225aca27145a229406c433d8732320213dca6504f625b442092c7196a0cc451342ad85520cd419e404581e214cc25a813909fe15f453286c10aa60114a3c8a4b199a3292022c4b502720114156857d14ca1a5419c84dd1aba1a9c07884ff0d82154c299964f111a20842b684dd099a26ea34ac69528f228ca360c9f1099627744f2457d89c60ab227fc4b5027214cc15684dd008a28144fc83830672138c6ae8a650d4e277438989fb13fa22344108990896b537c156804507950ab602280f1055a12d4a6f85330aa615ac42192cb0f06122c15b8a3f114e26c496985ed0d4e0e744ac8335144d12d629989f113b6278c265833913ca11a442196410ad511a696589590d4e4b4a156c533008a03c4234838506720ab42a9856b108629b42a985330f061b0405692cb07063f945b381210c1a1cfc25a880d08a21d8a25ad2ad13fd0ab607882ac88d30b7c2a989e2878b03c4541433d84e65372055c55308d1011600c8045067a24ac44883c513ba0f141cc85530a6613741ba962f1aa20edc3ee87df258e068c06a80cf090214cc1ef8ccd046202ac2888986878b0e642a9853306ea15f440683df0ec60a5c1db87dd0fbe4b1c3c181a32c3a035405684fe867b011426e83ad01e257ec4958c79027212046ff8a9d0ef105763538d5c808b14cc022833102b901161d680f12bf60cc419e87e52c82011200cc019067229044288553078a12d40378019063a0e6448c84dd0afa0dcc47983b492330e642a989d290a303c44f944b5896a13741e2801906720c744288553123204e40bf813d13a21a544ee8a3293a30dd451d491990a2154c25a801906720c7416f855309ba0dd4b0588f394761f7c09e878302fe048495e4851896a0f1400c833901e231e44288abb14ea132c4ee8aae90a312d426e80f100320c7419c8c7902720f1424095fb0ef30cf43ef8783259627c468686a71b42581a25ac3c500320ce42b1873910a10f1600c8339066a0c74078892b14ca09ee2a7827b078a14cc2b58841258e32d451343c58a9e0e644e9427babf614cc2b5884d0fce37044f1415d8aa60e64ae68896803303c42b183c5030a061c097813504f61de4383838d04e600640ae88f30dce16442f38d3b27b909ee1e28187026a061486c8ee7215e09ec48c821f096925063fa86e70bce108a48cc15f12551de6a59873887871cbc1e1473f94a6250417244618fea2464373427385523e4c4ec8e468033059c00c807f04e50f164e88461074e0aa47c983c50e0e0e344ec8e470c3e1aec95f82a91f26276472393b902ee0e9c2b1826301ca07ac39e8ee7215e081c84443c5874e11842b1873f070a0f1239fc5630e7e1de477349eb8aa6254a230c46113a313cc6eb44b5896a4382230c5632966384c07882a91f2627441c689d91c8e187c0bb93b90d76071c1d3826301ca07ac23049d9831a37924e8c5630e723b9c2b187390ef3) (q (ReplayFast.packedGroup 6 0x32c2b5409981322b0a057cae30133595414b83312c550116004803d00320104003813901e201141ba853301322aac55284cb2caa2a7c421878325965874056871681330dd429983950b3e0c9c4f087df0fca3c949658821015a5954571871715850116020848109da002401e80190a66001c0788aad072a167c19389e10fbe2bac4c38547159500f60788007003201041f2806f007a0eb42b18927062100f653e95d314e6138c2a78dfa8033001c0924009878a001e01e8399056e0104245853306ea00240718019015e0aa419a8f93074e01041f28009008a00f41cc8007027203746ae86c50d7a071c1958099119604441ab95508223138c61540998a660e646ab8099027a024446b40dd801200f41cc855309ba0a5c46440af801200f41ba85330732006415b80410916037405780e38e0a0f3427f81c102ba13742f640af8732122c15b8c81015e1f744da946e81bb010400c8007007a011400483750732537c09c85630d86249c0888128813314cc2a9856b1142210c06a878319665872004c045007a010400483e5066a038a004c045007a0dd42998399056e01042a9848b04ca026407180dd063a0024b0589d109ba1f740ae857c813300f41ba83990032001c02081390d860264088c4dd12ee357206ec3c3167d011601e837500320adc020848b09da22440378995008a161c057c5330732154c64087dd0fbe4b1c3c192bb03464af4b0e862901aa019408880ad016602bc09681070eea02440458741005210bc4c54045856e010403784ed007a0dd429983990aa6122c24792bb07d601040378b4c807b0104a6f803d0a6626542a980dd008a132c0d3856b09ba16320d3c04107ca537cb128533066a04e442192cb0e261a9c27c8d5c808b537c1f28c18807b006400394df0aa6010401e8495008a0bbc265842b09960dfc29982b729be154c020848b09ba15ac4208843258e1e0c9658197032a1c5405680b3015e3404306834107c5011629994df0272158c2a486c31072549449386870d161b8c9db81a7008a15ac26e80970846109425787f50806126c24289a30509011642187830c522fca01ec533056e537c2a980410272122c276848100de589401e804509960f5421687130d4e36845f9442d9106223496383bb0b1d011603784b4807b589424084ed0a66154c2458aff16320e74a3c8b0d161e131c4248843007a0112215c4cd178611f45f54341873a52245e142ef981a11f45e540459082210c96392cb130e06842a38764800f010400c813905de01141cc800707ca0cd40718c810fba4b1c95d813d0fdd038e29983750732154c15b8139091610ac2b584dd1aba1a9c071871302ba114c44140e3acaa2cfa003c04507320bbc15b8041091609941a08375000e32043ef878301c613fc5f08e3718cd001e02282b700820d041ba83990aa6122c1328533000e123c4c292bb09ba0fae0ae83990aa615f41f543418082537c1a0442b909a1f9c198960a808b0bbc02094df0aa610ac1f28533008a15b42b584d909ba13344e440458082537c21583e51636210c965804488570bbc02094df0aa61254299842d085615ac26c84dd09961636266965517d510b6a6f804105de12542a9842d0ada37ac4e4442d90861e0c42092c70aa6122c15b837f0c52065c0ca80b3015e0f8c1ce8deb17850f8e0d181a100ca044409687750e8225340a2896685df0adc020813909160994276806f132a0f8c1ba82ef085a161e0ae84ff8a620e642a983cd08a715f44d4415d82721e0c3c587df111e582c686831d02b910b61cc848b01c6232c2c342ef86ea0e642a9848b0a66123c95d81a3000e10b4583890710ce4bac177442d8aa60e642458951027f1f743ef803d8f0615f2003c5530732123c0d192bb0a662c242298b4912160c9409f87e5053a3c9441088db007a0ee400343e3856e0104a6f806f0a66120427685530272122c21684ff07020f8c441888d258e0eec410858d17920e742c7458d856e537c2998553258e16342c7c57d034116361ce88a28afb4b1c38281a30382219a1f1d64f29960f8c3538da117dd13fe60a834728f22fc2216c55316320e0c58b842c89b35954606442b9082210c21592c7259613641f18bc9196a302a26ccc0d028a2f2a24acaff08fa2c4a247d2c70fba0dd41f584538b3e2c22216d479161910ae2a9884110864b1c96592bb03420e745e48bcb106a2bfa1eac39d17990f0e23e8b08808b537c02243419d6220e213bc84325962baca658aca846b0a746f84221830e05f426e960883d72f341ce81450b1a301a0a5ca6d149a26ec49840e5846a2ca2022cc1707c63062020c0f10082011454140d989c62622022c041008a138c13280e51676243c06c40e5808213fc02240998aa614cc2b5884d0fce210c3c18841258e0f0c1c6809916364aec95e960b068204f4090831d03d502662a985330ad6210c3c18841258e0f0c25b8b1b11424aec95e961d06820194088803d0132052a022c041008a0e3407283750aa614cc2b5884d0fce23f418e88430f064af4b0e803d1142026442092c725760444090813d00ca0d040a584b703d70884585414b82961df4487874681cb010406ed4df1635010607280f101ba14cc022827703d6137407882772c1a22441ea8c7906220e34316858f0a964e2c2f586bb01da071c15386230d1e) (ReplayFast.packedGroup 6 0xccaa687830fbe5634296815d033a02cc60c419daa3200cc4b88de082bb00ccaa687831086272c3ef958d06f614b43b5856b09ba05743e983b5019a0c740ab892482bb02cc60640cd92e22d542d68b02815f09ec52f827b019a14cc0ce899b15f629942a7847f015e00cc095883f04ca1d74666815c84cb266c57d8a65006609942a7815d08d6035c515426581ae28a2057c27b1336067400380af0eba0992057c27b13362bec532847f033a001c512812b107e29b4299827b13360674a9680ae846f138c11b42af816e0a8c1918e4e84f709ec0dc82af180e2bec62b42af837209ec0668533051f153c25b8c29180e2cec87b8c4110763184ab8801918bd09ee06685330372044413d828f15f61dac5a08c2d189214d42358783108643dc2b4428f95f6001c5db415d89be057213dc27b025611fc26f883f15f61dac71288430ad20a3c238846b189e55c4628428f984230e42379571186d09ee45580328223001c5f98b1b173a14d46dd8bfd0f0611ac42183cb0ad1033629981b9022203340ce8a3715f624aa0cec4df134e2992066c11114be03340888007033a266c132cafb14ca11fc512812b107e29b20cec85f13350336088819d13362bec532854f01990676088899b07121dfc088899b015f2bec0578a64825b0cdc0ce411182221c8c0198afb025a049411dc1a718ae318487b8bd7046f0c8c43b41a7825643dc0d38bdd0b3231aa0d3c12b08fe20fc06b8be4825b2bec09687230066217c3ae80fd0d52069c0f9c6e318ae2f5c6208c5f0db2074632585b2834f13943b581a71682197c6348bdd0e4a1ad422c9660834f07040d380d717a5070606b8be2834f11bc0aec5691c4a210a096c72316ee2bec3918033024a2df406b8b58824b1c8c1d286b282231c8c088803303722d8c0928c072a3206e40958c19181e04a626f8880824b00cc1bd81b9180e30645e68b1b0e0a4d941cd82a303a1044639181b9016700cc1bd80b30c5a04443cf951902c6055c28b8daf1a3e02b415383dd055e047c0908bff03321e1440f8c072ae6303a088c0b300662d8c1bd8c07179a2c6c095839b054608a406b8c0f2a1e0d3c9c586a707960c8c72894d30f8e141c407896481af0a8c190845e816700cc059879f2a26546428c80d516c636ec5fe8c07182e2c6c607846f0256192c14784df08fe15a4402884310de1e0c40e867f24b6127430680ad07b502ce019837b16c602cca88950f01aa0e4c6dd8bfd179a305c58d846f0546192c1478229084d02ce5b180fd1b760dec5fe8c07179a305c58d8c0f07360a8c237864b0452137c2b488411cf2043a003c2b7000e00cc45580d68013025c367894110c634847794007800e002405980e281e33bcc2b38cd681c706e455e40dd8b52591c9aa80d081b7140430540d9826a02540c340d7800e02cc4cd40cd94b2281c53580cd14d902ce1c282b7067202cc15b94df010a12dc11d8339070a00243bf86e315060a2c55680cb86523ab2059d3af006502be53580458a9e28c425986d9100100f6217893c803318542388da50ad100260da8007808a0adc0038033007a00642998009010a08ecb2a8843109a1e0c96587e70b5a02bc55d960307022d9cb27833f155d02be15b8339070a001c0428033007a0064299965510864afc6e68aea808b0064022403d856e001c019801900120f9404284b71ba5006615b8007010a138c29982b7000e02142a7856b109a1f9c421878304760e7c6ab81411082555406d80d7007a0064004848b015e0e7c15b96250afa06540cb890b154d02be2d68680807b0adc003808509c600f204cc42d25a500f629982b706720e14004800704760e7c09c8d57027a091c1ac83c080330adc00380850a66138c15b8009007a0f94003823b073e122c042854f096e55542b58d5701ae2104421884d028a4b1c3c187e7003216b44b1964d01660f8a00cc00907ca006201ec0090ac6268419c896f06b20672004c2b7000e021425b8033007a58344b68843259600244bd8aea80130adc0038085096e00cc01e960d12da21343f3823b008a16b455e82b7000e021425b8033007a58344b688430f0614cc00480452c660484b2680ad0c520dfc11d8229071a1e9c42088250a9e0bd419c8041027a2b745748acb29860a3c36c8aad0552447c1d0817703e6294c98f8527046d011615b800700662a0a01ec2b7000e021427182b7007a14cc003808512da210c3c196330242002411d839f1aae04f4020884d0fce16b444f404186720d1201ec2b7000e021425b80d904760e7c299895f2aa9006615b8007010a08ec1cf85331aae0514aaa80df1601002615b8007010a153c0198009003200f41bf89e90b4a27c201ec2b7000e00cc13d4019801214cc15b8007010a153c25b823b073e00641548335007a24ac4b68d571086213409e87830fce58cc2d6812105be0e1469f403d896e03644b6884313fe536c5024019873e14cc25b892b12da355c4218145259628bc9568a2c80130adc003803313e60adc0038085096e08ec004892b0f2e2902004ca0700120adc003823b073e0cd42998085096e138cb2a8d57108604f43c18861066658cc2f881212812187a004c2b7000e0214019823b13e614cc1cf847d09c6555406f8a2a800f01040228995066a002401e85330032001c07880af09960264b2284691086))) (q (ReplayFast.packedGroup 6 0x595a1a6c15106990f560dc8025036d0b7e0dc853311c10ac6012896b056253341a2855313760b7c503434592a614cc4ed8ce106890ac64b58a4107b60f54012896b299a001c1f38a25056234a453643e7800e28941f1c10f14bd0f6e012896b13e50f564b58a4112d60f4c5038a59004a53342d38a6a87a700944f943cf972224d438043cd8e3e0f165f98d7317f90f0e1e1892f18310f0e04b84f907d223e42a3862d0ae21d4a1cdc52f126909b6299961d0f061f7c421835704da372cb2b4357951e26445484345879e15b21a0ca71151e132c54c426f86ea09ba19fc025012e0fa427c88f914de236c090869f11d651aa199c5332ca90c8626e95508633137400384e3176603be04b83e928f2107420081c48167009457480ef05de0b9c299802501662b5217fc0ad05eb13e4aa842ef804a2a0a175c99107722b1a173c02502490a3e2a8880883b7154454340ef804a03ba0dbc10f15b904960038a9a81df06dc07140af815a253a02dc3ef0962456c02d406b9b924d0a022c1572a8900960228025140e299457d806b137632c416f406b815e00940228a6509da12042af815909a64fc42f78afb1482001c5128a0714b20cb40928a6b05fe1b6c035828e808b011401280ef137501160128a07004a011429982e7074a153c0038a2503b6240453642e78a9e03bc01282df8a6629344cd8ca4856318b4147412d800e2bf2077c025140e00940578045000e03bc42f8547144a29b411b8a3102ae1e7c19b85170a3213e49b98185025a1422077c007015e00940778044851f13e441340ef8a6628944cd80ef02c7240c53640ef9482153c14784e32caa28c4077884302ae1e7c50b8783069a245428c964d07e202b4641412d830a28f40b1404585620e942b1812d008a009451842b1808a12dc01280af0ac60ac451881572a261cf481484f921b212f425f90c300020ae62f79134856300944cd428f8a66595442687e706662902022c0250a660bac53584e30089091682d9277097a49820b1c91502620602092c53303720492077c3970641009605781d1004a09141478245004a03bc17a80af03a20ac4a89808302c6055c3b580e70fa60d340e28029012216e40bf831d09ba06e457942b1979e2c0c0dc84ca848b009407782f5015e001c16f803305ce153c29882ef05720ac41228bfc85df2f441588bf285cf0b7c01980ef0372240a16fc02501de0bd400380830573153c2988b8f17a62f44122c46b03b5009612280ef05ea02bc0e88007004a2d046168d9b1891091607788ab046e00ca0b9c229057103be05781d102e603bc122828f97ba0ac4607424585ea02bc0e880ef0a6605cc1ba82452a26020c0b181570ed6039c3e9834d038a00a404885b902fe0c7426e81b9112d09160038bcf17122c0c474832d03722782077c17305ea02bc0e8828f01de09141588be517a22c2c5ac84e32ae21f6c5f142b1aa26058c0ab833701ce0d341e985b8848b02bc0e88173051e03bc019837b0a66153c17a8b1b17e62d8c27180b704522ff4235828b039e15a4992824481df020c5f280ef17990a3e2a7817305ea02bc0dc828f2a26020c0b1815701ce0d340e28029012216e40bf831d09ba274c4b683970cb6284a147c53317a22c2c61e965482e705cc17582f5015e07441478c6b168230b4607957101de197c6348c4504f60f9c43887a083a3544407580e7038a0742147c17305ea02bc003802503720ccc3ef87e50f06208495e812103a21dac6ee8c2c83a30564158417385be12dc175800702e62bf45a68b1b06f603bc147417385be22ac0b9803305460dfc299854f03a20a3c5c28c5108d6138c36c856905de2102147c03305d612dc37180af000e15241c4957101fa099435494d5051d0746151854f17fa2d8c19184e30db211ac2b488410f96508a0b9c2df05d612dc37182f518722fcc5b5957105ce30dc07e8c210d520742077ca1d029e055407783892ae24ebc0b9831885bf0bac25b86e305bd00960198025176d0cce0dc897085eb02bc003831105fe0bd2190c28d14710c462a3879f2a26058c0ab851901ce0d5c1a6845500520714048959c85ff157c0ac84ed0902134c9ef8a69286d0bd63dc82f1812e17da177c7cb13a90b7e0dc85d4851f0a8c1cd86d905be07441478b4a85bf0e6c1518b35051f08a40e78db10a4109ee5b18afb16f909962a7803316e62d645c1853308de138c36c83230ad221142fc9176834f31cc4ce8c50833b31244ce8c6882bb15a4a0b8b68824b0a6c6e1410faa9a1e0c42184e505fe0bc2059c29b12d20ee2057c0af0166297a057c0b3015e001c0878783108632c463e894a8223001c512410faa9a2892066c32f27d102ce455810f07521acc087879f0a9a546445580b3015e2ddc59d8c07051a0e5c066410f915602cc057811115f60eb4019837b0a662ddc59d8c5717ae0a3c151812501aa043c42090f712d9043e5eb839b045231043d8810f0d461c1462f957118c1049637f94668223301c0198b7716762f5c1468d630d99033687b88c8816702bc29688ab006655341bd87830fbe210c05980cd02222bec3b58936819b272c019852d033a1f4c06683b50f3e055c18e854d0f2a15aa059c0af115600ccaa687831086272c29680b315f61dac2b5856d024a2bec019852d02ba55c40d3415d95f631a4237856e8167) (q (ReplayFast.packedGroup 6 0x2402d832307d60d0405981b50a921cbca75860d149a189c52c43eb80b606d400480b30682217c19184f9099a29b21e9c4f919c651ac24186c886ff240c5324341864629ac02d8009064606d427c8007144a07d60fa8dc68647016c0da8533001213e42a9809705ce25ac08680d5014202b4b23964d038a1e04a52817e85cf25ac36780a101df025c27c83e901de1074675842482230fa44b0405b87a6001c00484f9012e02cc4b5810d068e016c19b81290222009477980f106fe0b9a088c0b306460f4c0128ae90222002401280070ac6025c27c83410e6a0b9c02d81cf20f5016e0eb93db2282016a1a0c0b302220024012800707121524a6a8dc715350b9e1a084cd15310446088802515d1044608882e7004a1c4457543e18e6a4a92088c0090a9202cc1c482e7004a001ca6a8110825b23e42ff842482232ba40e7829909f20f84885400980122cec004811107aa04b2088c2ef001300240888a5e87b7073c5d7411180120f6c1ea811087b700241e9415d8a5a153c0ae42778da22a2a110c2212bb20904b414221a2a61ab48f340098166002426e8025000e088413b809712d6043406a80ad068e0cdc09493db06fe14cc5498b870aa606d41ce8d2f0f550bde17b818686ff073c66b85671db241941019066868f025c17b88b0844302cc1108323804a217ca9682af812e38bc4b5422184420abc13b81b50aa6001c62f81cf068e0c8cade800508de3102157c02515ba09de2728008844300240038a5a825301ec4a040198aa606d4471856a801302cc00c82770252009415780090442154c299840329dd08860da810f18c100260128129055e154c003800917820e040da822107b500260128129055e14cc00c800717820024380839f036a0ab2004c03d004213cc00442af8a66001c1578a9a86f31ac435a8c60855f2bac56e8aad02561662094c0b3004a001c1c4812910be1cbc3bf95af06f20dfc15743d5836a043a1bfc1cf036a41ea191c32318510abe1578aca86f32e8c1108a9a864706d43a1412982520dfc19181b5021e317a191c1290aa60f54094837f01660e2400381b5021e10b41bc8533036a154c2b588430f06065c056810f06462f5a1bfc1290166001c5d7838906fe1dfc5c7437f86fe14b40da85530ad6210c3c18197015a0c8e1ce955501aa1922094c0b3003209dc09442af95ba0abc5564277866e057c1434129800e00942998a9b15ba2ab419182a315d239443e38821051e2b5200cc12904420064094852f086a009413b81db15a9006609480b3004a0e2400c952d0e5e1dfc1e4831d000e0fac1108add084e2b921f5c6e30e0208845468a950db2365a00cc129003208862a9852f016e227200cc129004a001c110801915c202dc30a84710a0a21bc6cf40198a5e00942a783eb00322b621f5c02507d644ec39d43eb8a9e0f562978018844314bc54b8a950a9e0062094c025000e088429983d502520fac62a8ad729de154c20143eb8a66153c56e81b50ad6240c42187831a3104a6095810f0d6a06d40948ae329de22243e294e28253043c0da812b02522baa1eac37f07aa0fac5d743d5952a154c0da83d487d7153c54d81b50b4a2f02110c0b30712001c11083eb036a043c215842d866e30a42a5832f039e5354834442b8a66154c0da856b10821f2c0878c5719822f5a1f5c221004a2b7457286b502560fac47d442786f2073c3d2422181660e2401280071536154c29981b50ad6210c3c187090242088419b842684434ebc380839f012e0882213c007036a2edc23e8b8e880706d43a743f18f521a3a1f5c8230f92538a0f5c1eb181d0b0616083430f650f6e5d085a5173d0f0e2a783c287af0e5c54443d5976a16945d343cd8eaa18121e1c4e3123d0d1627c817e867f184c61c43219b2a2b2218ccf4d063502e604b842281670c8405c80b3079902e605c80b3148102e605980b906420f0c19080b306310cf660c8c072b1a2e7218cc007173a0bfe0878c0685630e7c5b140b9864202cc1e680b3148202cc60b80b301720c64059802529fa0c8429982b101aa001c663856d073e210c58d8b630f0603a4076964d1a36071417f4321836a0c6601280b3157906de0c2885902f9049693c924b087e3de2059c1b7037204942a982b101aa0e640d192c70fba02cc003965713ed06de09281b90aa60ac406a839903464b1c3ee8c80824b0094059812503720d12092c2ef016606e42998025000e04943ef87e50f06208495e961d1aca048405689e92c820c842b54125804a02cc0dc800707ae277a059c2b1016604940dc855301aa0e640d192c70fba14cc45b8007036e595c16f42f5964e11ac59942df95ea11ac57b41b783720cf2092c1b90aa603541cc81a3258e1f7409281b72cae04b20dbc1b9073216b4b2b8700824b06e42a980d50732068c3c78783257a048429992c70fba58740568841024a595c00382f5126e2be2092c0e903720e641ba855301aa068c96387dd076e1e3c3c192bd0a665874056884111420b7c09296570242001c0db893705ea2eb20dbc62d0eed04960dc839910b6595c2a981b9000e0c6449b8baa816702cc17780250372001c13680b7159502ce01280b307aa049465d833f037206da1eac1b90a660b9c1ed87df0f064af4b0e8121015a0bd41ea43db837200941ea83db07cf0d3401e43db8882) (ReplayFast.packedGroup 6 0xe7c27c94851aad016e00480132cba12dc37184e3008203f402d8099155a1b4436c80d7253613e456e4099808203f427184b70012004cb2e86a90132038c0f9812b01ae05742378bd281c700240aa80eb01ce025c0f28ca90395026625b86e317c607040f186d903e613e48d2405b84ca2a2a009c0410012016c2b1873d0026026438080e3010a2e742a981b50a660dd45df89450a1610fc2388bc110da2e8a071c1b5033614ccb2a884d0fce10ac071409980260ac40da80410a6602645b18909182d026604b8046802701040048099004a115400980f119762af2078c0990e0200240128041157a138c2a781b911920a545744099834e0e4c07881a7013201040ce81b9072e240c5c241a7813201040df81a7157a01042998c1925e222344108bfd182e303c14781d10795069e04c81b925fe01040d38b84837f06540cec53307d6138c446882117fa0a3c60b419586f614cc0dc83c2813306541c9809901e303c455e950f181d03c61c98cbb2a1e1f4a04cc19501e2002402085630e7a21b4271810f0082158c39e8099072e06fc5bb41958082158c39e800910da03c40ec8195157a10b417f419586f6025c29996570fbe1f943c18821032a048411d819d09e609341758ad4849b05640bf423b96e626445b541d986f614cc1e1809881e3010400485630e7a21b407881b90082158c39e80fd16c62af45fe8c17181e192c0e884f307964a72078c1b90133138c2a7853301fa27242b48843103a2ff447d8b63180e305c325836a8083025c2998009008206d42a9809903b2043408580ad01aa03c4380839f034655543c784e30f0602144698bc081e3253c3c0878b258e223c0d192f1073e2e1204cc04101e208ec15881b50a66002412687010aa606d404b853306ea09bc15684e509c61be4042809917810ab60da8533055a22d211dc0410562002404b82b7008e185c0da8b6317e60e6c5fe40f181e201040da8533001208ec126c0e3010a185c1e7423b80820ac448b41db866209ba078c09700820ac402383d5180e002415b8617036a066c29985491a2203c405683c5129d03c6317838f012e097c12e8107045a03fc00a8fba81c70ac4271955510d22d8a023c32d04dd0106004809708860104023810d015a031407180250a662bac469878310865954042835681c714cc4a787830f16210c447965525e231ac57d8aea808f01042218009008e00943808abd153602142718aeb0a9e0932023c00908860adc30b8041008e2af44f5853319760f5c97f83210ad9011e020810f0886002404b8533021a042c05680c1017603ac4a783450f1607944478d2a80830024023802501c6025c085810d0176030405684430a660d1457580ff12420e0c03e80f115360ce4042804106c6138c0908785103e0bbc56e40f1812e042c08684f9115a0d1c67880f0808f0dec00480e3012e042c08680bb018202b42218533068a076c57580ff25e2008444683bb24b6066456e812109f2011a0edc0092cba025c2998afb01d6079411d40e38012076c01280e283b7002404b810d018a076c0854443801207640048453004a2af40048453004a27ac2218cbb08aa0214271887a88ab009454d44538886043c15b80090c2e114c0048097021a042c06080bb068a301c27c854903ca05fc688807d09521072229c443021e0adc1968009012e14cc086810b015a030405d826d1e4a0d14075839703ca2dda221c0090372076422180251579110e0048097021a18ec08581d903b7035400480bb018202b40dc809703b60d160e5869683b70d143c087870f064ccc401884317e62ff40ed8465088613742c1434586f614cc92d8199180e04841a2405da606017221fc295094109361cb824c879f0f3c5c943d7909a1f9c42192cb25e20f5cb2b442d83a2303a215c3751976109e19883b488074c0c6dc43f195d636cc54d43eba5e230621b3c3671b6d0f4e4b580ed09d2025c08680c11b4e08ac06283872cba4a941d183d30cb21a243438c9d04b60db43468791023216140bf43d3874608ac2d88d230fea17ec1f841e589f207921a0c33505c1027e317809e86470dc414894b685eb138c36c87cf03b504761158309074650f4a6f965d0a92027c306871901363344281811d01d203b405981c527d615820aad4670c9205540a7803484e70cd4139428986f60a22125c38104950bbe29b849e83b714bc0ed42e78c2e56f216fc37112b90afe0d9960a83a7074c4c142b187320ac215ac0c10ac9075625b81d4847b020c15f41af8aa619320b0c18b02c1067e0c4823c80b708e402d4085856e021208ec11d056902ce3838624804b329c0194009800e016c01280b300120bbc0cf8a0513b6154c4fb92f1111a0eec41088491add067e02d800905ce27ea004c0b300b600241738533000e0c8c04b84f90682154c4b5810d01aa591c05081c501a205fc1f7813d0962067c3ab86a70f1e0b7c0d782f48683025c19180b300b614cc012800714e22a040868db50fd10bbe0da89da8167016c50382ef064602cc1c4800900b6001c04b84f915fa02cc02d82e70a662cd4594846b1322210c3c196530efe04845858c9902fd01ae27c83e92ca6253c09080ad07a6338c2e2806a85cf016c50382e700110bbe02d82ee8647016c01281b51505052e2658a4c80b7016c19183eb068206d42a9814a8683))))) (q (q (q (ReplayFast.packedGroup 6 0x50f4432831d01a60216004822b0ac61cd4acc8013001200c45328a6b146229340428a5881c702540c2402f802600240878019005e5604069c72f14d900be0048387002629b45358d69096617e4009800900622994271854f0a6615a44218847108a2074435875111f61a0c48980d314bd00660038013036a27ca003c02f0292041c00380190456004c01880f107560474071854f14620e540f3402f802629b40a48155072a041c071854f000e004c018801929be158c01790f7064a274a0aac107000e00641158013006203c41d5811d1461052608380070032537c009822b006203c41d5811d1b9e038a08ec38b198a055c19a85971ffa3f0a078c10701c60064003838b01e24c0c421833281e3041c003801929be158c00980e30a9e00c429980f1023a044433e88d90dc629dc87b8001015a15ac2d5805c823b004c53640f1820e004c003863d020e001c00c94df0ac6004c071822b07160adc70980f082231c1c0b080e6820f004c512810709c6038a083c013020e058c0714107820e002407180310c1d041e00c800910ca0064004853301c625b44218783129e02b453b884d0fce043c7218a6a81e3006451289f31b1e11f451840e38012004c6b540198026285c078803301c600640788033056e00240098d6b02220eb41cb8106822304440a48013001235ac5368533135a12cc08e96548293004c0048d6b01e200cc60c85330c6e0ccc421878311ca253a00cc0f10066004c29980091ad600640888533002600246b5854f137615b408ec84710d600245208a6d14b226b43008a6a8223004c07883e30065038e00980e306fd043e0098a4081e3004c07841079482065451240f193e6285c299839f01c62994271814881cf0e2c19a89d904e60aa40bb8f931c59038e0188008819741941018ed8813f2b744bc8c4080d70a2c0f190ec80bb1b645e6405b8fa225aa020c0c50c6e0e3c97c402581fa4a2200cc3710031004e00480130ac601041c394df07a60f8400480130082537c04b83d30c76597401281b5194e14cc2b1811d00b62e3c1ce847d177e2e8c5d78bb708e213942798cc71aee0354281405b8aa606d429983d517ae11f46148c5718be11c457784f30cc6210c09e8783131a05fa020c00900b60e2c020806b021e00940da80130a66306460b805d17f901ae0208025036a0024009822b021e016c1c5937917fa30642018bf280b7010402d810f004a025c5ce8553036a14cc60c8bcd25e20e74035405b8ac6010439c8025036a0024009809701e2016c04c81b5067902661d3822b012e0d3406580e280830024009822b06120104083809901ce158c39e9001013e00940da8533021e27245e6847d0cc6303c09e8c17079613cc6aa85f92525043e012809700b5039e012809701cd026602080250012004c04b84990131041e04f80410012004c1158309004a06d404b853311ea09d481880e700b607ac448836681cf2e741cc826f064e2e3a04fc0410012009404b8563005e02665ce805b8732076a020c025036a025c02082ff012e00240098025008208ac184838f0ac6152404f873d265a1c9c30686a70136016c1bd8553036a14cc4e4856d10861e0c3e18197015a09640e694d91799016e27c8097015d0096004809700260264a6f83d3194e016ca02831d0c760e1c952965d0ac61cd408e8a9b13d6039c151802515b9039e5518aa1153e2aa435a84e5137a26ba04cc0090026329c55e80e7037202640048013194e158c39c8a9b020e03c619a8d8b05c1039e07380990012004c65380f1088206e44f58aad064e2b7427289d281e3329c24c8a9a81cf026400980e7037200246538a9b01e2041e083859f1559041e1f887de81e30ad41a683351b4e1c2c17040e7813200240098ca70ac6027c39e88391535026604c80090026329c55e40af84560e9c00d8cd101d203b40e282fc813f08ac04f4099815e06e408782b70012004c653809715ba13e407380f115d2044404c40e3820e0a040f48034813306e429989eb05d2038c2b68dcb01322b22078c1b90012004c65380970c2e09b40658cb281cf06e422092ff15d5032e07680e9012e13e40e2834d1b4e0fbca8a84b1084a057ca9088e7195902be004801304560c240dc82b7194e02bc0658acb01c727ac43e8aee819700240098ca715d102be004801304560c240dc8ca714ee02b4136409986f6210c15d884c810b17e417a406b9106223496383bb034632dc4a74047812e25ac04c810c80830e640234025a9ae13ac7284019872e0f0a009c53300120104009965d00321c0401281b500d602145df827d174901ae1cf81b50a66138c23e955501be2f4a012c0190e02002401280132cba010454d8ae9155a0bcc19c81d50dc60a4c065405b95a204340628d7a8033004c020801900b60f540da80092cba025c29980fd015e01ac13e8c4909e6038c238810d018a3082071c39f198e38c442b406b836a0adc299800918d2313c62f937107361e3c61b878300d623dca3c40af836a14cc5c18b7316b211bc1dc839d198e210c06a8783015e040a04cc0d5015a068ca06894e80b7004c1d6801900b60024b2e804101fa02645748ae50da213cc5568e310f7d026607e8afb0d5231a432f87bf17b9016e13d8a8a80330dec00480132cba025c29984b709c6016c0da83d508fa00644e08bd70242) (ReplayFast.packedGroup 6 0x6c05581050cce13ec46289b6820b48fc9af96511a9e04140ec85bb039614fc1284105a47e0a340ed40ab808e4d7c08289bf015504166a78046815704745e040478036011c055832d020a052456e88fb08be208c1a18e488293199c27b854115aa04fc56581d527a504fe14d83730a7a11b405b86150852111440387e70f5e0f32082c29b065a0dcc1cc855703660afc71f8e351a0e28ec3ef80d5027a1e0c09f8c2909f608e408283db2b7a003a082c9b3020904fe27b81b3047207d2055c04700362a6c14d83730732155c0d995c327c61f743ef92c70f06332406a8ba3027e2ebc29c80aa827f13dc05ac1930d95011e00d8047016a04fc5748047027e079c27b81b307320cb41b986cb057e27843ef8c3702831e0c0c9413f827e0654575413f865a06cc71a82f9032a06cc1cc8c6117ca0d3462883d113c22e1401e8c38816b006c02383730d624bc4444888f0f8a1f9c0a4409980fa51f2023c047177e06545e0404795360e642ab81b3066202e200dc0070132319404c801b18d6006c05a8047013204fc91f935f10e614fc128829516f904fe635832d25e2223c3f382bf15c90266003801b013231c404c80470cce02d400d813f26be157439b91fb02c904fe04c8047016a006c3338aeb0e6e06cc2bf8e3509ee318204cc007008e02d404c814125e2223c3f382df168e329c5c040998e0a011c33380b5065a006c39b92f111062224447881f0fce23ec15f809926be48fc507813e8133263c56e4047816a006c0238c6b000e319419692f1111e1f9c15f88890f8a2b949af855d17ba1b2c1618c56808f001c00d809918e2026405a801b008e072e2ae935f0d9605965f280d718c1011e6398aeb169a0e642ab81b30c2e30e429e8046813302d400d92f1111e1f9c04c8141000e2d1c653832317010506003832d25e2223c3f382bf15cd02669788889103e23ec44787e711061c1404c923f0aba4d7c365813f8f960cb41b88b7717ae594444286d904cd026619692f1111e1f9c15f8889103e23ec441853f15d22b743e587050d9615345418ad50c2e2b2c21487d501322ab436c8837097225fa04cc32301322a2a05cd5db017104ae2a18cdc816b006c5e08bb7000e02d45dd40b983660e6429f8375057e04fc51d40b5803602d49af855d0d96047205ac0b50afe13dc3218a9b175e06cc6a140b58e6e14fc1ba8afd1536185c2ab81b3174602e427b85410d96145c05a40b98e0a2ebc32186af08fe13849588437219502d64c380af86621f7c15f409f83664bfa020cb7516f61fcc5aa401b800e00342a281cd028201045db8bbf136e2a6c2ab8e3703662e3c00d8b4f013e2e9200dc01b01aa0cc414e8d06813f06cc1cc837503bd01060038371071e003419681e3008213dc643809f007e2b946348c49185a06cc2ac861d19da269451d8b7d0fbe02b409e822b0f064be412c86412abe1dba04fc1e3013e001c00684f7190e0cb41b880b501721b8c0578557036638dc15f8a3b00022f4c5e887df098212fc29e8429192102e6003800d09ee0d340e540af800e003427b8ad5190e2b2c236832d08821b8c55686d90d9615fc740851702ca025c08691e102161f840608751015d02d61968371197602e4545892d16e62dac2ab80b4817332ec1968371052a0b7c3ee87df0fc64b1c99987830f4621ac05c8557036625e451d8d07184204f44d28641024205fc2fc8e0f010e088a05ccad5159609dc2aa92b9085211b423185f507ea02e204fc007001a13dc1968371189e2ba40d982f917c60d3404f81cb1705027e0d9839914a101060f1832d03ce010462b8ae5025614e40d982bf25d6594a020c09f03d2010419681eb0732155c0d98e37057e38d43ee92c70346035400d8bd683d72b7456a8acb11f614e422f842910360d2c71141e996ee1aac545409f85be1f743ef92c7103a23ec04f41e798d22ba43558c5e83c7001c4df800c83b72d6406b8b7683b331a45f180d718bd02be003800d09ee15146d380af02621b8c25786a70e3236b437e41cb8036369c076809109d202ba0a1c0350219050657e8007001a05045a081d90396050c9af8a8283b3001c006854509ee075614f857f0a2e14641f48ce90e3212aa0a0c007001a15144db814082872c2c06b8b3a82832a0c1b881cd07322d045a58b29121e2cd42ab832d016b14f40d9846d057e28ec79287e30fc2050c0a080b5016221ac3a8874d0b15072e0e58b40839b001c0ca800c83971aac59d41c19a1633220dfc1bf15261abc54c41bf8d6235120dcc1b913722cbc91b86f3255106e6353883d165e4a4437c9238836b1a2c4ab41a7997200b20cec19d237e1be48f2419d8dee1bd48de419b800e31620cbcbbd15322eb45c685f91c21065639684da82c7157432a416189c21c0a0aec00718e1055e0038ae682ab001c5a34149865a073c160411d975e05b45c7410f89f60612083c007177503c60038bde81a71b8c04292088063001c0184085800e54ca019c007170100c60e78b04805f001c6254019839e281a009c007182500265338007800e06e400c8009021e537c43280130062299401780851449006600c8033021e00241c3877f002600c4532802f010b08dc518402f8012004c01780d3021e5014a1e886529be0c74511952d0109034e0038013036a07b2017c01300120adc017810f280a)) (q (ReplayFast.packedGroup 6 0x13843db40b7874600ac11584db0e66049c1c380b729be13ec36780970c760304085902b1b4e0774094841d0566096c176828281cb39040488101113102de05b822b09b61ccc1d1802b09ee049c9f080e5012e22b46818117a68e16c2072c8c30b1102de9f083a3016e0d4c1e0823106c2150427b833d01ca040e045827c81cb08c4085810d01da0bc449c40b7816e150426d87330746599401594df09ee0cf425784ad0b5e172c36493091a4502de2a084db0e660e8cb3280b7085e03940249097005204cc08b81bd11fe0fa427a84aa81cb13d407240e9875e0b84336866b23c1039605b810b01da0434153811702660e8c2a084db0e6659940de93cb11fe12aa05bc3a3016e03940769097020503961d1802b026204dc6d39424816f0e8c015804f2c8e03440749424807b1654b45402b8746092c19b83c106a60d5c9159405016e00f4b32802b205e00fc0728287256e0cac141834d038a13dc1878148850f190c066832f224e073c5a540e5807e48ac9f08643019a0cbc89391c503f246341878286819b1ac435a8c5c816f02dc01e824b074659948178337280a0c4a05bc337016e00f4358866704960e8cb32802b0da65014072937f11121d4406640b7807a1ac4333824b07465994015902f066e501408292b7062a178c2d7818d016d0c5633394090dbe16544a485ff016f0a3433891f30cde47fa01ec33704960e8cb32902f280a48ac57e8bbf17822e9405b8ba3007a054427d8924851313ec3678097068e042a125d02f020e40bc1a1824b0c2e0c541908155039e0a241f381de849705941908b452cba055419088890f8a0df4358836b039e0d241254343801a1cd4acd4315a05e0cbc083427fa3de19ac8f8420d8a8a00320ebc34b1e4207e4106402b866e00aa01fc1d727b6012c086402ba75e0e241e48363005605743998c7280570d8c01f827f275e0d4c94b80d5074e0d4418a813d00560dbc1e4940506ce055c35892f11106222496387c506e20d0c1b543719a1606921b5ce1d02a90d9e3998c4f16962ba40e7832f0ab21ac4978888311124b1c3e294c903490d8e8179405275e0e2401f831306c61c4459a4363a05e09fca0293af07120e9c1a8831506a600ac94b803f027a035418983630656156497885f90d620cbc4418889258e1d440d287030686137440594430126214a1b1c71115050c4e5a681cf053218ca01fd3af071240bc5e0902f280a2bf481783c906261ccc5df83a7174a02dc01f8ba2862740bc08340838106515a13fd3af074e0d44189827f12d50d5e1d3946886ab10ec985944d03e50d2e30c918284d74634920826b238909ee249827a858b0b1421e834a864300340ae40b78a7e02dc19041ff83fe3b547e381fd1f7107fe1aa8ed103fe3b3a1aac21710510d2e00296371e563c12184c37706110c0e1818c16867f12bca4182fa867b143c22b4333897612f482f4325a426488c21d8f6e8647102404095148643184461287d684a714dc129431193da40f421142f385e6314a184cb4312a10c0e2928b6285ff11b45fe42fd80362e5217cc51128a10bd665694f485e7317c17982f506ea06cc1cc833114a2313a17ac2f505e606cc71a8bbf119e155c1c6870706ea06cc5f18b83066a0aa424c8273048e04f41988a3a85eb065417981b309c20eb439b84fb21b10bce57481950aba0eb427d82e885df156c278857a85d753740c3405d80ba303a174c57f060615e2170d2010cf24a2216fd5150587014c08642c189e2271a0dbc153026253b20adc02907be056c0db4263839e041a0bbc27302ed06f667485190d9506362c8943081cb03940c68615067d06366c68c368317280c58f8008828f06f4160801504c500e61aa83a30782062c0c683df066e051c6d380ed0072098c02981bd1ab21b9a0a3c339031606341ef8147005201ec160c1bd17da226c43c42bba2b21c3a15ac10719260572156c1b302ad0a7e193923085370304b24428f8652079a146c6990ce219cc33d92a284fb05bc35b41a18ab2068213dd0f504ef20bc0fa4007800e55d213ac00708cd09be00393fc801b001c006426d800e31d2133c0071751099600395c084a3001c618424d800e55f2120c007173108ee00392de846f001c3bd4229800e2bc2111c00708e507d600384e683e7001c23d41ed800e11e20f5c00716ad07a60038b8a83cf001c5e341e3800e30020efc00718b5076e0038c0883b3001c63241d5800e2ada0e6c0071609072e0038b148337001c5b04195800e31ba0b2c00718650526049817e823b02840809584820b13bc2ad94ac816b1b6427094c310561132055c5c30bfd027e1a78a60810734d411f82411e95011e00d8012808303540e0403f901600f200dc0070036011c01f800d1762318c19692f11106223c3e587e7057e148c56f8b79010628745ec80852b5500fe023801b007e26fc91f935f176e353c196887306e6010414682290a461f7404f92690e0a31aa04fcbdb11722f5201fc047003600fc5db8ae503660cb415f87df0f06553462b82bf0fbe1e0c0d989e106e613dc05a8c2c808f001c023800d00361ce404f81070156020c04286e3052e4822055c007013e003408280ab052e066a082c007010a1b8c3d692088157001c196800d04720c446388b81086230ca04fc007001a041c00395c118e2027c5734047808e) (q (ReplayFast.packedGroup 6 0x176c2ef91110ee243b20e9c66704da074c88785db11e1074e333826d221e1a14888845b03da4e6c64241c3838606cc56541c382ca353c526816526be0b046168c2902da2f420cbc78f258e36ac3ee88a882f713bc0f440b986620a3a00cc2b30032025c0de8a6b056600642fc81c3032e025c19c816f066e05ec05c89550bf215fc3988a650c860de40a992a920c64a7c20884bd04b502e615980190386025c19c82ef273e00640bd816f0566070c19c82ef0c860cdc0478461012a0cf415387f119e610440ee80b8832f0acc00c81bd06722efc2fc801905660ce40de8bbf012e006419c816f05660cdc0bd81750cce070c5108539044a065c2bf895519e61cc408282ed03a61b842d193090c7208320cbc6670386025c00c833902de0acc19b817b063a54e42bf82a70e622994321819709c21abc94742258cce54e418e8411082e15fc19e87310fe2299432186e5032e13845b886af057619e493a41c3812e0064159816f02f605d41798955023e299412584171031047e205881881730b848f94019823e006404b89f28033094c159831d012e0bd4532801909b61cb452083990aae29b497f80b88033021c1298095012e023c17a8a65148229ac2ab837507320c7414e83b10fba4b1c66480d5195e32d43f087510fc61e8c3ef881d0f0617e411281c300320cd451840198676289447d8a5f00320af41a68c1d0c82293217ac17502f605bc159809705e6156c18e82f527b229041ba82bf0fbe297c9e78a6c85eb233415942f38a820bb4a9042f18a825482176c55b08160cf42694287850e27a2175c1b32695094e04b8252852357aca2d833a84a7047c0d6c28313e5047e0ba817b02de0acc08f855d035a0eac17582530522285a129c2eb02de0acc0ba817b023e15740d6839305da1b2c12942ed8aba06642bc425394da094c52f42eb82ea05ec0b782b31482047e2ae81ad06b2512c0488929067a047a170cd4d1a710ad614882528567025c004426b80060552125c26b0495058e34e8162854f13c417a418b8c1a062a0bbc33502ed09b601d826c85470eb400d40e58a920392055c5e701550a86a24800c85270664b184011802a0042146c4f50ed108a614b829104510a1e0d98a36850706cc5204281836628d213fd2bf070a04e419c835905d509f6099873884df0c0425e84bb209d09ae199905d09864a4212dd26d24ca415c26b84bf14c909568258301097e475a125d05524c612fc93341f183e229aa116c68f14d608361468671041a09fa113c58129e90836338866f0cea47e20f8ca590c96285a005c0970015074e692950481cb1ae466a40b399d61072005c00b0166109407281d319d6042a0e9c20d29ea0032072c00b083a02ce27d800c8137009c01080fe8017002c04d84a50165002e005810a81670434106838f018a24ca005c00b05ee0432005c10d041a074c97b838f1266030404d800d02160cf419f800b0262369a005c10b03a60e3c04d92f701820834006833d067e1cac31a94f504aa24cc05d93bd00164e8c07280ff00fa108c09c801b182e0c0c07e831d1e9a335c17f8b5b0526235204dc20d071e1cac306809b0e4e4bdc0068573021a02ec49984a30165074e106838f03a61294a4989330219074e106838f021a0314499885d0d86074c0bf82490675074e457800c836f0bcc60141b5887a36f20ccc20d0a8a00220b1d401226a0a02076c09712d613ec36780ed02c6545467b80532bc21a3a0b1c68928fa108a0a9c95b14c9051ea3e9129267d050e455816300110466040947c822f0c947b384391ed1024e05489aa80ff01fc9fb809302de054c08b810d021602842108028822f024c18280090ab60cf403a4109867a1342081c68f0329027e0858008812750049fb816f0845022e1c082970f7500d61c39567208216f408b40038012025c00680350e6a000ca6f83392cba022c00192bf06b60e1cb2e8137262e537c19c80350d161a2404f825b0216039405d869702fa04e416e80f10066077c19486af04d5000eb2e8035070e000c97e93af06b6025c0498103036a07c47834103801a1cd401a40e5821a042c05d89208127003401a873500064bf41ad838704b6025c9d7965d006a1a2c045c10b29d23c1a001c00d006a1cd401a83bd2cba0e1c30b808b045606d4049800304b2096c060862b0f7a1a7408140938456597407240038006022c01a83bd2cba024c3cc800304560e1c94b8d23007216441b681d303b9024e045822b194e597409b8035077a0c741c38767028e0354076836d02860a8408c868d02fe055c08380f125de53cc0ef84ed03b1022e04b808b0182024c05d810b068a5974a7480ad026e14fc0068383021205fc09081990f16223c38986a70569042608594e9001a13e432182b4820722b41f9841e812709545f6822681170e1c045825f04b2557c086408b8c2e10cc116836906c200d41de81b7021a04240458093020603fc28b92e6836f08b41b0850f0206043201ac009070e4a940198387223e03c41c383c707920ce418e92a52b02447c1ad8359001a055c083826f005e05741c1853f05461ac498a80df2902077c0ec84ed036e38c47e4835b002e00d4a22809e806b02b401a8dd5024254f40cc41e98e5a15da0dec73309b503360668bbe829313c40bf4031806207a209bc15d0267003400441278d5e) (ReplayFast.packedGroup 6 0x1cda0f3c735000f13cc2bf959b04ea03f400341e3a60a204a0c4d21b082e482a0a5c3990c9d003e536800909e2156c0a589f30312543c0ac86d52a220d7c1c98a172b3e501c00782b514bd052e53681b303ce28c40578a0703c6052a0f3c1b307320ddc0049549117a1f7c1308a5e815f06cc29f899f144a0e2c19a82a912fa02ba0f1c1050011037e14080df0366282a0edc8ab0d510756128826503a9048e1d4950f024608f4004412383b61dfc19b8351001222ac09141db808e0022093c1e303ce076c36c81268317062c31f83ae83db27b450f41e18d5e27c20e9c26f04a9073e4828cd303dd072e0dd803f000906ee1318154836b495444a9278834f3f843768fde8337352c3a24007800e480a0cac2a3183102ce27d80b282f7156c3fa80750fe100360068c68822f0c940da811682df08a40cd828b0395058e66c82be821312f486240bf8a7e06cc1b98239073257f44e187df0c1a1e0c05f80ad048611442e9800482070a640e7800481f307240d34093848a1d2c25f84bb20a5022632181b880db01b437986eb1fa901b67f586f91fad018eaf181b880c3000464586f30de2434202fc1070d62057201dc4f1263100de7b88f830df63e2a007c541090250ec0498528801b1b645f14005801a0014775800f2216017c0308063205a43b4883803722064fdc88686ef020500de0028eeb00c243b403191070be6017c816800f22161be4379911326ba4452006c163001205bc88680051dd600dc8838409220a00ec0b1800f2216042488a86eb22261bcc881806d001a02243af878d03ea03e424593611ff1058e0b7910d021201b40028163220e1794204910502f60a9c5329135021505ee0028eeb0076003c8858109222a1bcc881806d02d63fe4249819482c7001401b8eea821305bc88685e3000a3bac007910b0dd236440bd91030df2081c889911721da16fc34d9149005a06ec20487f513da0424186830b0a021cb4a05907502c6239c16d82f0837700140dd8eea82f70014775817b037700dc883417b82de443403680051dd6003c8858409220a05ec889871b092209da0bdc16f221a10248a48109037627340bd945e837745242a0945f2a4205ec16b88e6821305bc88685bf000a3bac2049105007601b4007910b0212122c0cac1f51e6620ca0b7c005001e442c2fa86fb0dde440c88a81bb001e17d400284228207101488a4005800a105c886800f0206442a002c00f22160014208810322190016882806d000a003c8859107083606540b7911108b60fdc3fb932b03a6444c3759687222a445c0f0910e83a7441c007841b032a01b4002816f2222116c1fb87f9102e16fc0e986670cd64d6c88b910f0b361c6431c84350445074e0f6800482df441c007841b032a4414036800522164104887816f22261be43759687220644543f58ef1270a4ea4876416f801e05bc20d4195801e442c2ee85db0bbe445488890ed1de2440c37c911302df038488b40f9892607d204fc0a126c603cc07c40878502279a036c19500da0acc0e9406d801e442c25b806d010e40b425e91070822027c77540878bc6003c88580871dd605bc0b4841722060cf42bf86f928f6444c4e6872d26b501b6007910b096e44543b984bb205a01b488341d3832a3bac00784b7006e441c2f281d30ee601a481641d3832a3bac25b809e832b003c885910d0dde065488a41bba65241820cac00f2216443425b86f50df6444c881883100324182081c01903a5027e01b9107013e1024882409f810e40b402f800f221600eca2f9113273a1c6a043c037080a441a01bc00f2216040c01b84b7097a40b49a890ed040e4fec88140378206018c043935121da081c2ef910307fa027c3ff8ff90ec200dc0444087810e003c0c2817f013f040c04f910500c6003c885805702d641b48169113097a065437a910d0b823d34113857f0e661cb453286e303760cd417e41d38df6440a0cac103013e44140318087032a440c88b83f5001e442c00284230b82074c3fd878d03ea1be424581092225074e1fe83f90bb6177c22e911121da3eb4344914c832b445c081809f220a018c0ca9113037600240068267067209f20ddc00f2216122c1f681f5105a4e141fe85d70bb6177c886911121da1a249a34195801e442c2e58109091607d4416938507fa175c2ed910d01c24442084c1332661040e031800f2216445425d94130ff61ffc37986eb0f1a1d84881911303ea122c0818009001a0224321803705ae3fe2081c09f220a4454007910b0dde443400284bb28261fec3c681f509161bac88985bf0ff2205c88b83f502062994367805307e6038421a911108b6088a081c55b0211027e1fa8087091a003e27d800f220e103c77581d3221a1ba46c89061043e440c04f87f513da00143b88ce503760654349868f077e1c8439c400f8206441400281d307ea107c279800f049608947a4424b83a644341aa81d30bf24432112c1010011040e20a8eeb080e441c03181d3221a175c00284f309f2040c0bc8ff9006e0024044810b0eb24e141fd845b22221dc48304103800a443488186f10dee445c88a911328da4f9c0dd810283a7074c20c8eea83a7001427d81d3081a441c20991050076018c04381950012042c11280890eb61d64995938507f611b422d9387290e44420e9c40d220e104c0e99104844b)))) (q (q (ReplayFast.packedGroup 6 0x55c10681a909a613440cc80c302b2273409a8417206206740f38053193601d4503894303c2341209ac15700660834268817919e605c40ab8033041a13440d48199139a178c09a81790dc21a8420e801905ca0b8c1c59118826b00cc0ab8135041a134c0b4841d033b170410941798066057c1068232829715640a58a4080db01b40d38fce82eb0dd4afe40bb8902055c05d8075224101de6929494808700cc07581a90332030c0d881a902e2010c0bc80c3006603ac1068157084a025c0ba81690436134c9f385ef00ee07d40c181ab03ee0474526921f033a00dc120843b27923db437a8f6a848307fc8c28205242107fe37c86f7249d00de01b843b24ae494c37d9214833b487c702819d279210ec8e641f5806608340ab804302d2134c10d85ef02ea06a4061819902e618fca02800719e6452c37041838066212c0198425012e03ce0d480c3149a00cc043921f08da29ac06fc1f513e501260b4817502ae025c02480f303561724acf813a808706a40618199006603ac0d88183006603ac0b880df003207340d480c3012e4f9c0218107035a01820c1c0df003200cc0c081a9018605c40c1819901d606c420d84cf0371037e01980eb0352030c0b8817f030e05640af807f048240c422481e7048656ec1238339048a1a1c142906107b207fc06f95dc848f06a401980c3033203ac12582470c7d092e083833a848f171c0b88cf7206209141c38656848b055c0f742438482171c01980eb041a055c204868b1e9a1342120c03301d606a40618199084a06c63458887092d05e602b8448825f0cd40bc820d02f605ac0ab84d30802391c169812f026a0ce40b881a903324d840ba821b143607546798213084a125c035894319ae053412e8a07149a34140f081b12b9208f60028d33087602120f0c2eb03c20a1a0a6c0cf01461e22031c5ef00c5000e0a68002821f043c00140e381c6000a0fac1f5000505ee0bd80028293052400140b38166000a11dc2ed0005047e08f8002837b06f400142338fe2000a114d47b000500ee01d8002844f0a3400140ed81da000a082c10500050896a3a80028447386400140b7816e000a0f4c1e90005087e144800284370a9c001421985de000a109c2270005083619e8002840f0be400142019a9e000a0f7c2e9000507aea07800283c7136c001412b8256000a0efc93b0005076e3fe800283b3233400141d785f6000a0ead4ad000507464db8002839b231c00141cb9a1e000a0e4cc2700050706a9c800283772dbc00141af941e000a0d4d4f50005065e9e9800282fb4d7c0014173a456000a0b8d3e1000505be2c0800282cb4ef4001415d8d96000a0add32f0005055e2ad800282ab13d400141378a82000a099c4fb0005049e39680028247157400141078e66000a078c731000503ae2bf800281a715e400140c38a86000a05fc4750016221a05ec003021a042c21194ad084a01f42ad844b28fa083205dc0030a821d2205cc21b0525022e9cf8e0280bf1244143404182a6062a01fd0a5204212f4850403389de000a018c993000500be1d092c30efd004e0178005002634c2017c90d04320802015c8872915004e0fd82131dfd002677b820321f5000e0018013007e00ac27e80088007004c05d8251007e00ac09b8009035e000c017803111064ab40ef4031904a03c40ef84c903b100be95f835906720e1409c827f05c6091c353813d02e24b4c085888301aa528a015c013007e09ac0098137020e4bc444487c504720e0c0788133020e017c0dd94d88027004c8178013001200ac0198041020e00bc018823b026605740aa817302c900be009800900560cdc01880090d9e25ac06180bd0136056a009c02f00250106017965d002500be0188137005e14fc0ab81b3133e010408380d5032e0702017c02f026e07240aa81650662022a017c02f026e00c40ab8155052e0eb409980be805f00c40ab815500660f44017404783c64b4a020c1370012265c3c187df039204dc1bb8426807f02e405d8009026e004c1bb803f012e011c1da87dd02164b1c02040bb8062055a02ac79100aa1092048c097138a01ae835896a808f004c01882ac807f0754018c0470012024405d803f0246076c01881d102aa06ec03540318012024405d803f024622ac01881eb000a0a2c0e640bb8006011a048d317008d02168b981fd1e25011e00488ab008e05bc0e58123001222ac02387b903de05bc04b8009021a042c042892900a209f40eb40858246224413e80d2808f002409181371156011c048836503a20acc086810b017603ac1a289291c8e37140be831d04fa049c37180850351074600488ab0065024604881e70535011e00481230482011c0e8950f069e0d6c091813701e2041c98a81de83cf013416141c984ca048c12641838b8e27ba0a6c15f054d043e2ad84f302be17f4692868b0d12043c26b9503062e13544f684870a023252087c6890d16057c2798d250bfa1cb436d89cd005a031c08787f10a3e12243058cb907be0d841ad83530466060c40895c70299043e27984110309038e0af84f30e5a043c07183170dba1b6c0f381c90d1d07d60de828283cf1a3ca7085e8821f057c18b86dd06ba4d7c2798289021e19942c9933101f6354c7e8410f8ab612042a086090cc9001e00381e703ea1cdc0af810f054e3914a1a41f5866e) (q (ReplayFast.packedGroup 6 0x29e053800b070e255c2de81bd0c71029e1c3822f12ae1884a45408f8bc231da01cc08d070e02dc1d180390456549c04790412acd023e11583a32966410466d408d870e023405b822b2b7609641678bec811b0e1c07d808d1a7a043405480a704be031c0658419011d032e05f85fe818f105c09540a580ba418414b879a814706dc5e48c0b054a2ae204fc13302fd02760998186811f041c0754087836606fa042cc0b0e762efa041c17d0359019e83085a1199e3bea02fc84f2bc5014682284bd233101367b586ef1ee5012e0de8037012a000c1fa803302ae0834269815f0093055c069820d083605bc67984d0806f000c1fa803302ae083426984d102be39ca016c15702b24dd2003c2390c7e033c0414003809a023c0038037000600cc2fa841b02ae034c0cc851301d605c400c9229243e133c321933103021734042804b11b9000e02480330bea106c1ff809501d6055c06981990a2a144c1038043044a08340b88019012e17e40288173149a0d5421c805f03c200b4ac280a300ce057c04e800301e640dc04287ed0195019e25b817b00ce48b494a86f1094e0eba033c5f504f61bec808923d206e082202fc09502ae00cc04b879f27be54449fa809f2279014604b8a6a809300cc2fa841b07fe0254075815701a606642898207008608940b8801900a2428c33b90a908720122028c03300a21bec8624051806617d420d83ff012a055c06981990a26081c021822501d605c437d90d3087219d4024cc37003200cc030884b099e4cc432184a70302173416d804b019500de003808f009a00640198037213e1bec85940378066006402480370bea00cc20d83ff012a17d4019815701a6066428a8513040e010c11280eb02e2006404b8a4d00a2045c907921300ce19d4535817303c21bbc90a92172662190c25384cf0b9a40ec065809c80a300cc02886fb232608148e540518066055c0698513040e010c112820d02e2006404b8e3d03da0274028958f21e6039c0334051949a1bec2ba4037806602541038043044a006404b9511013e00da024d20d0df6492201bca4d005b15d437d8116800f0134003802d248e00dc8998019242200cc0ab80d30332144c07581710092133c0c081ff24ae190c042804b03f64652025c0330032060448e82731c890126019924f0032012490840378066493c00c9211006e133c024c6f324b100de01980192422060481b81ff24ad00b6019820d02ae00dc0258411005a134201bc4110066055c106804d00321344269920b225a4d440fd9190800f00cc0ab808f01a60664026820d02e2006404b8095000e104426888b309a627340b4815f005a0b947398173006e4e7c85f4037850e4e7c80a849324c900b65f685c3001206f47a64007812a00cc1038043044a006404b8007005a05cc01b9511013e29340928439036900de01982070086089404b8a4d0066055c04b801902e2034c0cc8049008600dc0284049809217349989228806f006481b8182805b001c019841b012a055c06981990a2a144c02180eb02e2006404b802d0302133c01b81b90b9a3eec166911925a24b6a016c043012e00b401bc0fd045900b60198007012a081c021822502e2006404b8143006e04ec500958f280a00b2024d26f218e017c93e402d94d629340168124806f00cc0ab80d30332145428980eb1c8e0b641658231283500b62368439010e436a003c033012a055c06981990a2a144c02181710032025c0168049013a001c0f7886500ce02943218037243d02960cd82db04e500de10382250c864e7c01b8a4c8093010c0198207044a083400c809702f623741048439149900b6019841b012a05c400c8173005a431c05292290066055c0698199012e133c9fa8181009203ca052c03301d600640ab80d30332144c0af809d0006032c72280db243d00b601980eb003205cc20d83ff012a055c06981990a26081c021822502e202940b4821b018e1b6c0658e45005a174406dc08502ee190a016c02d038e036a065c7c101c605dc32e813a818f00cc00c817302ae034c0cc817127ea01240c140a5803200cc04b81cd149a014621c90db202e0144946408585b61c72026c171009a02142e78212810b055c019840b082e021489c913703aa23b437a913e810b055c019840b07ba006404292190312075447686f524390216042841702ae00cc205823b041a057c03a81fb232d021637d81570066102c20b926303aa23b437b926480cf032406780a5044900260198157001207ba028c493050d002601980eb035206640ab81d5026a10442048401112205c402186890046391c0148dff02fe061c3fa8159018e01440338e17010a335c23b800901ee032a042c66719ae3bcc0878005010a053421c917b03fa3c6a0a6c1f3289a31fa087c667001203dc087820304da43c2087ced71dde124c21c8add03662fa207bc20f03f208fc3348f028013002410781f91e15019e07b82851aa6019a063ce47021a57bcb2480f705aa293414281912b92078469b4023806603ac34485fd02ae075409a841108121794021806b018e00b40878335025e1fd40bf8159099e1a9416a814d04ba05e40118cd7047a0a0cafd410f826a17942fe8043006603ac34480c7005a10440b88187030a043c26787f50d4a0b74009417984ba06446828b28826b05e40b880430066) (ReplayFast.packedGroup 6 0xe60aa8039067203644278385027200fc09b8165035200ec64782ab127d00ee01c833902aa04e409b81a901d600fca02965d0dc6004a01cc1550272089c01f8137000600ec01c81d1043e1b3c0cb83350016037201cc13702aa00ec01c8165035900fe0bf8019030100ee09b800303d601bc39b40399bae055400183e5032d0006810803f097e104420588c10001004e099821f00261b5c09183a503aa0f041c3801b81e2041c0204013803606ec0098107026606ec10f80f100a2354c036401b826603c400d8081007206ec0b38113030e102c08f806319e900e610f813301e21b5c091931702ba022200dc21f026603c4083801b0dae048c98b81d502ba190c03b921e8037041c07e815303e249ac7f492a7251208dc9004013843e04cc1038073127e009c07a81692b66046c2d480f1020e105c7f182290026056c11280c904ae09e4a458e212bc6054c01c401380ee09a450b4003802606f40018a65043e006c0be81d1009a0cea00dc003037a299436780ad043e0c74099820d0542025c035896b00360cd402482a3032a04dc0778939156a2e5c29f82490d62027c09080468037000c0de8a650d9e02b410f831d15ca006c62b85391302303a00dc003037a299409982a1041a025c4b58129043e0cec37186cf015a035403580eb026e057407789390272146c28e854d018221fc2578229027a1f44353894705920f7465192db0c1a1a2c01d4013826606f4001801312d60a8410f80d5063a006c024833500b60744069854d00f61f7443a8075057e306402e94c5180d01ee96380752b8a2f340d98cc880eb2b745758abd02da2ab202dc1330026025c4b5821f00360124075820d0d9e01ac0de8003018603b402682af018233bc03e80291c8e0a44009801b009204cc061821f066a03ac00180ed00b601363678133012e01ac3dc82df063d01263678133054225ac0758097037a000c321804901860bf407683111286558c8188424809306f410f833b02fa04cc150864312d603ac04b800301a6146c28e801701da185c17382fd072233944a140178266025c035801701fe026c09d8dd4803704cc0758207041a1b3c04b806b043e0a844b581bd000604dc0778939009217f42fd80b30d1203e402687910676006c1248c19013e079442e807b12861ac45ce404d826e04e4afc4049826e04cc04b806b12d603bc367820d000608040de893902ba1534056821f01aa0a8421288ad07ba500403e8099057207940e280ff028e565409e84af261e183413c833b0d4e00ee1c98d1d009200ec0d98aea80930174033403ba712070c441888b0a764b1c40181a5088e10a456a4013802629b4024803b149a06f4001804d13e6048c0be815d146201560b68a5e809b0a0c6eb8399119602bc5034049837a290201dc1bd148200ec06181d1037a06b44f98399125e0cc4aed8a5e807729b4009c12703c5002612e8221140d000e0998171020a01340018187030a008c2678009084a015cb2181b8801304cc001804d030e06140af820d02ae06f4004805500ea004a011c423083a015c0ce400382660834026803b02e207a40ab81bd012a000c04b83f5046613440af9351138a4fd46798049004607740d6939f213241dc0fc9084807700ec45983f500050136082817102660064026821b00fe05f40508cf3084a33ec1f9407f826607a40b88019009a05249b080eb025e08340ab84d3063a06a42958105008606f4333807f01be06f409981e902e203ac0268019029204bc33381570086083408281a90a560c74269936100fe021c048810c810f021c5ca4091826603ac00c804d029204bc09081a902e207a40de80ad01222b7454d8cc315d5024618e852b008f26040238c1880ff01fc05680a70122432a053cb95130206fa048cee321c6426413690b7081240c486e821120ed01fe086807e8117033c027806b01a101fe9cf8a4d0116432c21e8f42809b04140b880190266057c05084252062108c267807f02b207a40de804d0842590c0488e0903c20852026c019021a04140b8813302be028421290310846133c03f8043009a0b14526404d826604140b8821b02be01fc05080a7084a40c40268ec91eae07f47a840a1837a023e004833a809b04cc054804d011e1bbc7c38ec7024e190c16a80a0811f04cc054804d0bea108c7cc81270c860cd43fa808e81531bc437d8f84814f04cc91380190846029c7c18ecb1f161bbc7cb80bf0fea02a205fc0191d960c1c054c20b1eb1029e0999227014e04cc913801908463dfc3758f8f1f1a049c00c810d273e0cd437184cf025e0522053c13300321bd4763821d1ec1028610b8f4e811f3d6c766820b1f19023607880ea80ef293452c846d14d5017e08490bc80a355649ad833900bd00e60f8939f256500164b58051007203ec046801701421a5c490810101fe01f400280a9067205ca028c03901f6023400b80a10d2e248408080ff00fa001406285910bc2014403b813302fe04b409c83f280ef041c3484051818a0142002c0c5070e2fb4053800512ae01462fd80be800b029c2f185910b3a0e1c047800b06c20d6c127831b03b61b240998077018e0014065865f0c0e074c77981f900a1032e8b4920103f246c2002c00d19ae19ac33c8f1d22fa07f400240c7875e3bcc3758942814f0314053835b03b602a62ff81332841))) (q (ReplayFast.packedGroup 6 0x5452680090246055c0d6813314ca153428d85171c6e28c41a08a251c6a33b41968a5f0fbe1f844e887830ea2190409085f91c72088a00ac00700120dd40918157035a04cc532851b002a38dc5188341144a33b40a087de802b001c0918157035a299428e851b14be00543ec8911146100560038a5f1c6a2892004c00714b20dd40918157035a04cc532851b0a321434503814b2cc636143e681450fbe29345368a310f06064c0048de32a9a02b4512844f071a294c0bb400180020612009c0070246354c5208a6b03e259f450b4011824627ca005c00713e5002652f80078266001400181970266001c04b810b0846109403e821f000a066400581a914a650049a08009066a029403340098266025c3678007084200240cc81a900060014035800b01a202f40db80ad05460212004c1330d9e001c210809700d6042c211807d0052087c0028039069a0cea003c133012e01ac106810b0d9e00140018007026e03bc0cb800b1271001e099809700d6042c10f86cf000a000c003887f009e00241638e4705a201f420e8cef19ee01c40cb40098d9e0024008809702160054099800710fe025c367804f02760454ae3821f000a042c03582070026022c11280ff0b820cec00183a7268e0c62009c0110266025c003887f0d9e013c08580c519d633ba008c00500060762003c21f000a001c0af808e800f04cc04b810b027a17d407580d5043e0c7400180110d4e001c38c914901c213140cc800b066a0744069854d002611041ba801707660ed40d98234802f11043ee87e1258e1d440d28add02c22b92009c097021603540028003014601740744011812e042c367801100260a4c00accf70165004e09980050006065a008c097021601e410f806b000a0cec0a8802903ce02ca000c097000a29040048097026600640088005020a299419881ad00024292008c011012e04cc009801500320604425885d026600140018245026600640308181109640dc47785f1026633d200ac411041a4094119805f14c9004e04b80468023002404b800d800a06b2004c123000a000c09981ee800b04cc00240078006001caac85bf00721b1a002c005012e000c535800d0efe40bc1c38009140d003600a8005012e054c371800d000607c407e801101f6354c7f44011800a0054371809702a6000c00681f101fa375c09181c1074a33fc0b48f95031e406a006c005012e0064a028a072966000c04b8a6b001328040818a24800b00340ef801f00260034004800502ba01ac367810b03ce005c05b80d0800b001400d80150022002400987910041007e002801b002a004400480130f2207040dd814f003e0086371815300cd007e0f389288037005400294010845004e19c803a801b001421180110026002419c8791002a1b8c00180eb011a0efc00f817f19f60034010807d021604ec1f483ed0036337c32b400d8012007c67d817f002603ac1df83bd011a00443fa83390a3a146c002801500064cfca3e859d0b2216bc837836d001a00a4449806b031a08b2006c08d0012004c19c8791002200543718005000604c4006401f811a004400987f500120ce43c880150dc6048c2868517000a000c0b585a90102046499f85910b5e12bc006c3f300961b3c05e844b0019004e0918011000a00540c381850226059c04084228023001400a8337030a108c2029401005d003600680328013001421240078b2a52e2002c015000600d401b800507420cdc3ae880b043e061c3bf902f005e0e1c05580110c7e033c503818b00121bcc00340118062004409d4005806a00dc07580f10006014401e879d268e004c95f8005006204b43c8801f0d9e112c011401fa57e000c0968791268e03ac07880510095001601e8003006a00dc07580f1002a00ac002813719de04b40f3805300b2097400d4005806a00dc0758003007a004c95f934701a6048c0968791003e009c367800503ce0342013c00300ee335a00fc0150006007c013806b02ce299403b8092802700541d183bd0026061201ec035284100de2f18015000600f42ff40358bca005401a8069030900d600a83230812000c04680510396179419c8015007e571c99f403381d203344a1401582e201240018037043200cc00a821f0d9e042c0218339066e33c409485d91ce61314011c9431de6033437580e8802b0124001803700460ce419b8035002a2fb410c804c806b179c9fb86e72b8e052200ac0030092008c19c8337006e08640198015006a44c402693f708c10136262804a806b000c02480230672131401b8219006600d46b685d9273e07c48d791ff04063cd2025d39f1285008e0018033009200dc0c2815f020a061c03b820d004617942ff817b0b86246a024c04b00920ce481a8791066e0864019815702ba0834321817b009a4e7c10a404d8066108c81a810515f601ac367810b03ce100406880b701fd01260198425020a00cc0c2815f030e217402b81b9009204e405d404980ae33cc1f9403ba96600ea023c00300ed01062708a5e80770ce410f800303e20ce410f803b00060ce410f931701f60f24078902f01fa00e402093f51aa63f4c7f386f91fb9010695f835906720f24078800301fa0e1401c929b24861bec37c92a725665844af185fe807700ec81781530672000c07e80030352030c03b92250de649ca01dc00303e1) (q (ReplayFast.packedGroup 4 0x7c52f40118006001c1d681ad002e293453589f3004e004c3ef87830c821f843a887e310d61f7496380110b6e02c445f954d14be01dc52c85590342005403288df02e2191c532400d8006001c00b8a4d14d60c24536400b8006001c535800b052a285a005c00700160dd41d68011076e356c3ee400b800e0032000c007075a0084141800700420eb40d683ad001605f4011833b0006001c0be80170002006400e81530dc6072407e81f12485002e01c8025001600ac00c802e803b007408e809c805f001c53281331462054c3718041053d00ae0038a590012000c003800b002e00e4012802719be00a40e78a31142e03f40f88d9c8053000c004800714d6194c36a813d14ca155451880b514bd009e0018007053a29aa012c00700420eb404140218006001c00b80ad14d62934010829d0b6d008e0038327065a277c0be8a1880430eb41ca8007002205f4518401f800e000c53586bf0fc21d442fc8331071e005c88481530086075c05c825d0d4e40c440a82708037001c001801700ee07c4012401982b2000200bc00903bd00560d98162802706cc0ba400182660002008c007002a002a004c005000e004400380090562000c091854d035a354c0d18793258e1ed43ee80128013001c0018a6b000e002400ac399148100260038a41000e) (ReplayFast.packedGroup 3 0xa001c5208007000205f45188003000e00041d680090e1a1cdc00781af00aa2992004c003000e04cc000817d14d6002453286d5005a07c450b82951c623672004c007000205f425b895b0dc6006c0038a6d000205f452c8009144a00e401440098006002400381330002005c52c81430ca6293453582b701ae04fc52f8a0707de067c07280448003000c003800b075a29ac00b8a4d13e606b46c28a07001a0004193832d1462044451240018006001c1d681ad002e293453589f3004e004c3ef87830c8200046c28a07001a002c0088a25022228c44b98a6500de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38689 : (runProg 6 (evenMask 217) (s38689,get4 s38689 0) p38689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h60 h63 h64 h76 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7211,(R u1 Z3 1)⟩,⟨(R u20 Z994 20),(R Z4807 u8 8),(R Z7683 u88 88),(R u20 Z994 20)⟩,⟨(R u100 Z1800 100),Z5733,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2681,(R Z6479 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z129 65),Z3868,(R Z7417 u80 80),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z5220,(R (R Z7807 u64 64) u104 104),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z5960,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2865 u64 64),(R Z6622 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z380,(R Z4340 u103 103),(R Z7500 u64 64),Z380⟩,⟨Z1391,(R Z5446 u103 103),Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6128,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6807,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4594,(R Z7576 u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6334 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3451,Z7017,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7296 u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z1011 20),(R Z4831 u8 8),(R Z7706 u104 104),(R u20 Z1011 20)⟩,⟨(R u100 Z1868 100),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u8 8),(R Z7435 u80 80),(R u65 Z221 65)⟩,⟨Z1254,(R Z5250 u103 103),(R Z7832 u64 64),Z1254⟩,⟨Z2161,(R Z6000 u104 104),Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z6664,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4388,Z7516,Z459⟩,⟨(R u20 Z1415 20),Z5475,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,(R (R Z6828 u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z747 u13 13),(R Z4636 u103 103),(R Z7610 u104 104),(R Z747 u13 13)⟩,⟨(R u93 Z1580 93),Z5623,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6370 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3510,(R Z7069 u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z7318,(R u1 Z42 1)⟩,⟨Z1111,(R (R (R Z4858 u8 8) u63 63) u127 127),Z7727,Z1111⟩,⟨Z1945,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1945,Z1945⟩,⟨Z2785,Z6550,Z2785,Z2785⟩⟩,⟨⟨Z285,(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7459 u80 80),Z285⟩,⟨Z1329,Z5278,Z1329,Z1329⟩,⟨Z2205,Z6034,Z2205,Z2205⟩,⟨Z2990,(R Z6708 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z525,Z4462,Z7537,Z525⟩,⟨(R u29 Z1472 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z6238,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R Z6941 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4691 u63 63) u127 127),(R Z7638 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5652 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6414,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3563,Z7093,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,Z7390,(R u1 Z91 1)⟩,⟨Z1146,(R Z4889 u8 8),(R Z7774 u104 104),Z1146⟩,⟨Z1996,(R (R Z5852 u63 63) u127 127),Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u127 127),Z6588,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z321 u8 8),Z4236,(R (R Z7478 u64 64) u80 80),(R Z321 u8 8)⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨(R u60 Z2245 60),Z6076,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6787 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z4524 u103 103),Z7554,Z551⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6302 u80 80) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3359,(R Z6975 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4772 u8 8),(R (R Z7665 u88 88) u104 104),Z936⟩,⟨(R Z1734 u36 36),Z5703,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,Z7156,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R Z7231 u88 88),(R u1 Z7 1)⟩,⟨(R u20 Z998 20),(R Z4814 u8 8),(R (R Z7687 u64 64) u88 88),(R u20 Z998 20)⟩,⟨(R u100 Z1847 100),Z5738,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2719 113),(R Z6486 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3876,(R (R Z7422 u64 64) u80 80),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1199 u88 88),Z5233,(R Z7813 u104 104),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R (R Z6628 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4356,(R (R Z7504 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5452,Z1396,Z1396⟩,⟨(R u45 Z2309 45),(R Z6138 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4608,Z7582,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5592,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),(R (R Z6346 u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,Z7022,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R (R Z7306 u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4840 u8 8),(R Z7710 u104 104),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),(R (R Z5801 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,Z6518,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R Z4006 u8 8),(R Z7439 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5254,Z7840,(R u93 Z1281 93)⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨(R u60 Z2947 60),Z6674,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4406,Z7520,(R u14 Z477 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5480 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2328 109),(R Z6188 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z6838 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7620,(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z5633,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6382,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3530,(R (R Z7081 u64 64) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7333 u88 88),(R u65 Z63 65)⟩,⟨Z1119,(R Z4872 u8 8),(R Z7741 u104 104),Z1119⟩,⟨Z1967,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1967,Z1967⟩,⟨Z2793,Z6560,Z2793,Z2793⟩⟩,⟨⟨(R Z294 u78 78),Z4198,(R (R Z7463 u80 80) u104 104),(R Z294 u78 78)⟩,⟨Z1337,Z5283,Z1337,Z1337⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R Z2994 u124 124),Z6725,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4467 u63 63) u127 127),(R Z7542 u104 104),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),Z5504,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6256,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3321,(R Z6947 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4707 u63 63) u127 127),(R (R Z7642 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5659,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6422,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3570,(R Z7106 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R Z7400 u80 80),(R u1 Z101 1)⟩,⟨Z1154,(R Z4899 u8 8),Z7789,Z1154⟩,⟨Z2003,(R (R Z5859 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨Z329,Z4248,(R Z7486 u80 80),Z329⟩,⟨Z1359,(R (R Z5309 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2269,Z6086,Z2269,Z2269⟩,⟨(R u60 Z3054 60),Z6793,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4531,Z7562,(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),Z5555,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z6311 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3375,(R Z6984 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z979,(R Z4777 u8 8),(R Z7669 u88 88),Z979⟩,⟨(R u100 Z1749 100),Z5718,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2612 113),(R Z6456 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,Z7168,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3688,Z7243,(R u1 Z16 1)⟩,⟨(R u20 Z1002 20),(R Z4819 u8 8),Z7691,(R u20 Z1002 20)⟩,⟨(R u100 Z1854 100),Z5743,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2748,(R (R Z6492 u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z178 76),Z3881,(R (R Z7427 u80 80) u88 88),(R u76 Z178 76)⟩,⟨(R u20 Z1206 20),(R Z5239 u103 103),Z7821,(R u20 Z1206 20)⟩,⟨Z2150,(R Z5984 u88 88),Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),Z6640,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4366 u63 63) u127 127),(R Z7508 u88 88),(R u1 Z408 1)⟩,⟨Z1407,Z5457,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6150,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R Z6818 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4619 u63 63) u127 127),Z7588,(R u14 Z688 14)⟩,⟨(R Z1552 u78 78),Z5599,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),(R Z6354 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z7028,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z7310,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4848 u8 8) u63 63) u127 127),Z7716,(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5809,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,(R Z6530 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4020 u8 8) u103 103),(R (R Z7445 u80 80) u104 104),(R u14 Z256 14)⟩,⟨(R u93 Z1293 93),(R Z5260 u103 103),(R Z7848 u64 64),(R u93 Z1293 93)⟩,⟨Z2186,Z6016,Z2186,Z2186⟩,⟨(R u60 Z2959 60),Z6682,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4419 u63 63) u127 127),Z7524,(R u76 Z489 76)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5484 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2332 45),(R Z6204 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R Z6873 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z776,Z4656,Z7628,Z776⟩,⟨Z1627,Z5638,Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z6395,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z7085,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R (R Z7342 u64 64) u88 88),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z4877 u8 8) u103 103),Z7749,Z1138⟩,⟨(R Z1973 u104 104),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2808 u63 63),(R Z6568 u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4210,(R Z7468 u80 80),(R Z298 u78 78)⟩,⟨Z1345,(R Z5288 u103 103),Z1345,Z1345⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z6735,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4472,Z7546,(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),Z6270,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,Z6953,Z3333,Z3333⟩⟩,⟨⟨Z908,(R (R Z4719 u63 63) u127 127),(R (R Z7651 u64 64) u88 88),Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5679 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6430,Z2574,Z2574⟩,⟨Z3589,Z7122,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R Z7405 u80 80),(R u65 Z115 65)⟩,⟨Z1169,Z5209,(R Z7798 u104 104),Z1169⟩,⟨Z2044,(R (R Z5868 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2847,(R Z6608 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z340,Z4314,Z7491,Z340⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨(R u76 Z2275 76),(R Z6100 u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3061 60),(R Z6798 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4546,(R Z7567 u88 88),(R u76 Z600 76)⟩,⟨(R u29 Z1501 29),(R Z5562 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2461 u64 64),(R (R Z6318 u80 80) u104 104),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3386,Z6989,Z3386,Z3386⟩⟩,⟨⟨(R Z984 u84 84),(R Z4782 u8 8),(R Z7674 u88 88),(R Z984 u84 84)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R Z7188 u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7285,(R u65 Z21 65)⟩,⟨(R u20 Z1006 20),(R Z4826 u8 8),Z7698,(R u20 Z1006 20)⟩,⟨(R u100 Z1864 100),(R (R Z5752 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2755,Z6500,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),(R Z3983 u8 8),(R (R Z7431 u80 80) u88 88),(R u1 Z195 1)⟩,⟨(R u20 Z1214 20),Z5245,(R Z7826 u64 64),(R u20 Z1214 20)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6654,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4377,Z7512,(R u65 Z446 65)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6158,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,(R Z6823 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4625 u103 103),Z7603,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6359,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3471,(R Z7036 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,Z7314,(R u1 Z38 1)⟩,⟨Z1095,(R Z4853 u8 8),Z7721,Z1095⟩,⟨Z1936,(R (R Z5816 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2781,(R Z6540 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z270 u8 8),(R Z4032 u8 8),(R Z7451 u80 80),(R Z270 u8 8)⟩,⟨Z1315,Z5264,Z1315,Z1315⟩,⟨Z2193,(R Z6026 u64 64),Z2193,Z2193⟩,⟨Z2978,Z6692,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z501 76),Z4442,Z7533,(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),Z5492,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6216,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6932 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z793 14),(R (R Z4671 u63 63) u127 127),(R Z7633 u88 88),(R u14 Z793 14)⟩,⟨(R Z1631 u64 64),Z5645,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2530 49),Z6406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z7089,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R Z7370 u104 104),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z7757,(R Z1142 u88 88)⟩,⟨Z1978,Z5845,Z1978,Z1978⟩,⟨Z2820,Z6578,Z2820,Z2820⟩⟩,⟨⟨Z315,(R Z4224 u103 103),(R (R Z7473 u64 64) u80 80),Z315⟩,⟨Z1350,Z5294,Z1350,Z1350⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨(R u60 Z3009 60),(R Z6779 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4512 u63 63) u127 127),Z7550,(R u76 Z545 76)⟩,⟨(R u93 Z1489 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6280,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,Z6968,Z3351,Z3351⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4732 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6438,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,(R Z7148 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R Z7409 u80 80),(R u65 Z125 65)⟩,⟨Z1187,(R Z5214 u103 103),(R Z7803 u104 104),Z1187⟩,⟨(R (R Z2055 u8 8) u36 36),Z5939,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2856,(R Z6615 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z349 u103 103),Z4333,Z7495,(R Z349 u103 103)⟩,⟨Z1383,Z5436,Z1383,Z1383⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6120,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u60 Z3068 60),Z6803,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4552 u63 63) u127 127),(R Z7572 u88 88),(R u76 Z607 76)⟩,⟨(R u29 Z1505 29),Z5572,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6323 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3417,(R Z7010 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z990 20),(R Z4802 u8 8),(R Z7678 u88 88),(R u20 Z990 20)⟩,⟨(R Z1787 u36 36),(R Z5728 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6472 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3645,(R Z7203 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7212,(R u1 Z4 1)⟩,⟨(R u20 Z995 20),(R Z4809 u8 8),(R (R Z7684 u64 64) u88 88),(R u20 Z995 20)⟩,⟨(R u100 Z1801 100),Z5734,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2682 49),(R Z6480 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3873,(R Z7419 u80 80),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R (R Z5221 u63 63) u127 127),(R Z7808 u104 104),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2866 u64 64),(R Z6623 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4342,(R Z7501 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨(R u45 Z2302 45),Z6130,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6808,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4596,(R (R Z7577 u64 64) u88 88),(R u76 Z615 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5583 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),(R Z6340 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z7019,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R Z7298 u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z1014 20),(R Z4836 u8 8),(R Z7707 u104 104),(R u20 Z1014 20)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5796,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2768,Z6512,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),(R Z3998 u8 8),(R (R Z7436 u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5251,Z7833,(R u29 Z1255 29)⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z6666,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4392 u103 103),Z7517,(R u14 Z465 14)⟩,⟨(R u60 Z1417 60),Z5476,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R Z6831 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z748 u13 13),(R Z4644 u103 103),(R (R Z7611 u64 64) u104 104),(R Z748 u13 13)⟩,⟨(R u93 Z1581 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R (R Z7070 u80 80) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7320 u88 88),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4868 u8 8) u103 103),Z7728,Z1114⟩,⟨Z1946,(R Z5823 u103 103),Z1946,Z1946⟩,⟨Z2786,Z6552,Z2786,Z2786⟩⟩,⟨⟨Z286,(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R Z7460 u64 64) u80 80),Z286⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2209,Z6036,Z2209,Z2209⟩,⟨Z2991,(R Z6711 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z530,Z4464,(R Z7539 u104 104),Z530⟩,⟨(R u29 Z1473 29),Z5499,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6242,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z6943 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4692 u63 63) u127 127),(R Z7639 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5654,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,(R Z7095 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7395,(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R Z4890 u8 8),Z7776,(R Z1147 u88 88)⟩,⟨Z1998,Z5855,Z1998,Z1998⟩,⟨(R (R Z2838 u103 103) u127 127),Z6590,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),Z4238,(R Z7480 u80 80),(R Z323 u8 8)⟩,⟨Z1356,Z5301,Z1356,Z1356⟩,⟨(R u60 Z2248 60),Z6078,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6790 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z4526,Z7555,Z555⟩,⟨(R u93 Z1494 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z6303 u80 80) u88 88),Z2435,Z2435⟩,⟨Z3361,(R Z6979 u88 88),Z3361,Z3361⟩⟩,⟨⟨(R u20 Z941 20),(R Z4773 u8 8),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u20 Z941 20)⟩,⟨(R Z1735 u36 36),(R (R Z5704 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),(R Z6450 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,Z7160,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R Z7235 u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z999 20),(R Z4815 u8 8),Z7688,(R u20 Z999 20)⟩,⟨(R u100 Z1848 100),Z5739,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2731,(R Z6487 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z172 76),Z3877,(R (R Z7423 u80 80) u88 88),(R u76 Z172 76)⟩,⟨(R u20 Z1202 20),(R (R Z5234 u63 63) u127 127),(R (R Z7817 u64 64) u104 104),(R u20 Z1202 20)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z2877,Z6632,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4361,(R Z7505 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1401,(R (R Z5453 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6140 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6813,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4613,Z7583,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3458,Z7024,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7307,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4841 u8 8) u103 103),Z7712,(R u93 Z1070 93)⟩,⟨(R u45 Z1885 45),Z5805,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2773,Z6520,Z2773,Z2773⟩⟩,⟨⟨Z244,(R Z4008 u8 8),(R Z7441 u80 80),Z244⟩,⟨(R u93 Z1286 93),Z5256,Z7844,(R u93 Z1286 93)⟩,⟨Z2183,Z6010,Z2183,Z2183⟩,⟨(R u60 Z2950 60),Z6676,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4414,(R Z7521 u64 64),(R u14 Z478 14)⟩,⟨(R u20 Z1424 20),(R Z5481 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨Z3209,(R Z6857 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z772 u80 80),Z4651,(R Z7622 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5634,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z7082,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7334 u88 88),(R u65 Z64 65)⟩,⟨Z1120,(R Z4874 u8 8),(R Z7742 u104 104),Z1120⟩,⟨Z1969,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1969,Z1969⟩,⟨Z2797,Z6563,Z2797,Z2797⟩⟩,⟨⟨(R Z295 u78 78),Z4202,(R (R Z7465 u80 80) u104 104),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z5284 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R Z2995 u124 124),Z6728,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4468 u63 63) u127 127),(R Z7543 u104 104),(R Z536 u12 12)⟩,⟨(R u29 Z1479 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2363 109),Z6258,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,Z6948,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4708 u63 63) u127 127),(R Z7645 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5661,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6424,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R (R Z7110 u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z7402 u80 80),(R u1 Z102 1)⟩,⟨Z1155,(R (R (R Z4900 u8 8) u63 63) u127 127),Z7792,Z1155⟩,⟨Z2032,(R (R Z5862 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2843,(R Z6600 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z331,(R (R Z4250 u63 63) u127 127),(R (R Z7487 u64 64) u80 80),Z331⟩,⟨Z1360,(R (R Z5312 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u100 Z2270 100),Z6088,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3055 60),(R Z6794 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4532,Z7564,(R u76 Z594 76)⟩,⟨(R u93 Z1498 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2458 u64 64),(R Z6312 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3378,Z6985,Z3378,Z3378⟩⟩,⟨⟨Z980,(R Z4778 u8 8),(R Z7671 u88 88),Z980⟩,⟨(R u100 Z1751 100),Z5719,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2613 113),(R Z6458 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,Z7170,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7254,(R u1 Z18 1)⟩,⟨(R u20 Z1003 20),(R Z4822 u8 8),Z7692,(R u20 Z1003 20)⟩,⟨(R u100 Z1858 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2749,Z6494,Z2749,Z2749⟩⟩,⟨⟨(R u100 Z180 100),Z3946,(R (R Z7428 u80 80) u88 88),(R u100 Z180 100)⟩,⟨(R u20 Z1208 20),Z5240,(R Z7822 u64 64),(R u20 Z1208 20)⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),Z6644,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4367 u63 63) u127 127),(R Z7509 u88 88),(R u65 Z434 65)⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R Z6819 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R (R Z4620 u63 63) u127 127),Z7590,(R u14 (R Z692 u13 13) 14)⟩,⟨Z1553,(R Z5600 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6355 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z7311,Z35⟩,⟨(R u93 Z1083 93),(R Z4850 u8 8),Z7718,(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R (R Z5810 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z6534,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z264 14),(R Z4024 u8 8),(R Z7446 u80 80),(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),Z5261,Z7849,(R u93 Z1299 93)⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,⟨(R u60 Z2961 60),Z6684,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z495,(R (R Z4420 u63 63) u127 127),Z7525,Z495⟩,⟨Z1440,(R Z5486 u103 103),Z1440,Z1440⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6210,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3310,Z6876,Z3310,Z3310⟩⟩,⟨⟨(R u14 Z780 14),Z4666,(R Z7629 u64 64),(R u14 Z780 14)⟩,⟨(R Z1628 u64 64),Z5639,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6398 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3538,Z7086,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z7362 u104 104),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z4878 u8 8) u103 103),Z7751,Z1139⟩,⟨(R Z1974 u104 104),Z5839,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2810,(R Z6570 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R Z299 u78 78),Z4212,(R Z7469 u80 80),(R Z299 u78 78)⟩,⟨Z1347,(R Z5290 u103 103),Z1347,Z1347⟩,⟨Z2237,Z6060,Z2237,Z2237⟩,⟨Z2999,(R Z6736 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z542 76),Z4491,Z7547,(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),Z5523,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6272,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z6956,Z3335,Z3335⟩⟩,⟨⟨Z926,(R (R Z4720 u63 63) u127 127),(R (R Z7652 u88 88) u104 104),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3591,Z7124,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7406 u80 80),(R u65 Z116 65)⟩,⟨Z1170,Z5210,(R Z7799 u104 104),Z1170⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z5871 u63 63) u127 127),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2850,(R Z6610 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z343,Z4316,Z7492,Z343⟩,⟨Z1380,(R (R Z5430 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6110 u80 80),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u60 Z3062 60),Z6799,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4548,(R Z7568 u88 88),(R u76 Z601 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,(R (R Z6319 u80 80) u104 104),Z2467,Z2467⟩,⟨Z3390,Z6990,Z3390,Z3390⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z7675 u88 88),(R Z985 u84 84)⟩,⟨Z1763,(R (R Z5724 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z6466 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,(R (R Z7190 u80 80) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7288,(R u65 Z22 65)⟩,⟨(R u20 Z1007 20),(R Z4827 u8 8),Z7699,(R u20 Z1007 20)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5790 u103 103),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2757,(R Z6502 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z200 1),(R Z3984 u8 8),(R (R Z7432 u80 80) u88 88),(R u1 Z200 1)⟩,⟨Z1216,(R (R Z5246 u63 63) u127 127),Z7828,Z1216⟩,⟨Z2157,Z5994,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4378,Z7513,(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5463 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3196,(R Z6824 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z724,(R Z4627 u103 103),(R Z7606 u104 104),Z724⟩,⟨(R u29 Z1564 29),Z5606,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6362,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3472,Z7039,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7315,(R u1 Z39 1)⟩,⟨Z1105,(R Z4854 u8 8),(R Z7722 u64 64),Z1105⟩,⟨Z1937,(R Z5817 u103 103),Z1937,Z1937⟩,⟨Z2782,Z6544,Z2782,Z2782⟩⟩,⟨⟨Z276,(R Z4042 u8 8),(R (R Z7452 u64 64) u80 80),Z276⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,⟨Z2197,(R Z6028 u64 64),Z2197,Z2197⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),Z4444,Z7534,(R Z510 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5493 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u127 127),(R (R Z6934 u80 80) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R (R Z4672 u63 63) u127 127),(R (R Z7635 u88 88) u104 104),(R (R Z802 u8 8) u12 12)⟩,⟨(R Z1632 u64 64),(R (R Z5646 u63 63) u127 127),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2532 49),Z6408,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7090,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3816,(R Z7375 u104 104),Z87⟩,⟨(R Z1143 u88 88),(R Z4885 u8 8),Z7761,(R Z1143 u88 88)⟩,⟨Z1983,(R (R Z5846 u63 63) u127 127),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),Z6580,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z317,Z4226,(R Z7474 u80 80),Z317⟩,⟨Z1352,Z5296,Z1352,Z1352⟩,⟨Z2241,(R Z6070 u104 104),Z2241,Z2241⟩,⟨Z3041,(R Z6780 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z546 76),Z4518,(R Z7551 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z6969,Z3352,Z3352⟩⟩,⟨⟨(R Z932 u84 84),(R Z4769 u8 8),(R (R Z7661 u88 88) u104 104),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5696,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7152,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R (R Z7410 u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1191,Z5215,(R Z7804 u104 104),Z1191⟩,⟨(R (R Z2056 u8 8) u36 36),Z5954,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2859,(R Z6616 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z350 u103 103),Z4334,Z7496,(R Z350 u103 103)⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6122 u88 88),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u60 Z3072 60),Z6804,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4589 u103 103),(R Z7573 u88 88),(R u76 Z611 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5575,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2484 u80 80),(R Z6326 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3422,(R Z7011 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z991 20),(R Z4804 u8 8),(R Z7680 u88 88),(R u20 Z991 20)⟩,⟨(R Z1788 u36 36),(R Z5730 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2660 100),(R Z6474 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3647,Z7206,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7213,(R u1 Z5 1)⟩,⟨(R u20 Z996 20),(R Z4811 u8 8),(R Z7685 u88 88),(R u20 Z996 20)⟩,⟨(R Z1817 u103 103),Z5736,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6482 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z139,Z3874,(R Z7420 u80 80),Z139⟩,⟨(R Z1197 u88 88),Z5224,(R Z7810 u104 104),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5966,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R Z6624 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4352,(R Z7502 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1394,Z5449,Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z6132,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6810 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4600,Z7578,(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),(R Z6342 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,Z7020,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7299 u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z1015 20),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7708 u104 104),(R u20 Z1015 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5797,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2769,Z6514,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R Z4001 u8 8),(R Z7437 u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z5252,Z7835,(R u29 Z1261 29)⟩,⟨Z2176,Z6004,Z2176,Z2176⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R u14 Z466 14),Z4398,Z7518,(R u14 Z466 14)⟩,⟨(R u20 Z1418 20),Z5477,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z6833,Z3206,Z3206⟩⟩,⟨⟨(R Z750 u13 13),(R (R (R Z4646 u63 63) u103 103) u127 127),Z7616,(R Z750 u13 13)⟩,⟨(R u93 Z1582 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,(R Z7078 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7330,(R u1 Z45 1)⟩,⟨Z1116,(R Z4869 u8 8),Z7730,Z1116⟩,⟨Z1948,(R Z5824 u103 103),Z1948,Z1948⟩,⟨Z2787,Z6554,Z2787,Z2787⟩⟩,⟨⟨Z289,(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7461 u80 80) u104 104),Z289⟩,⟨Z1333,Z5280,Z1333,Z1333⟩,⟨Z2210,(R Z6042 u80 80),Z2210,Z2210⟩,⟨Z2992,(R Z6719 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z531,(R (R Z4465 u63 63) u127 127),(R Z7540 u104 104),Z531⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z6246 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z6944 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4702,(R Z7640 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5655 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6418 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,(R Z7099 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R Z7398 u80 80),(R u1 Z99 1)⟩,⟨Z1148,(R (R (R Z4893 u8 8) u63 63) u127 127),Z7779,Z1148⟩,⟨Z1999,(R (R Z5856 u63 63) u127 127),Z1999,Z1999⟩,⟨(R (R Z2839 u103 103) u127 127),Z6592,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z325 u8 8),Z4240,(R Z7481 u80 80),(R Z325 u8 8)⟩,⟨Z1357,(R (R Z5302 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u60 Z2254 60),Z6080,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3049 u124 124),(R Z6791 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z557,Z4528,(R Z7556 u64 64),Z557⟩,⟨(R u93 Z1495 93),(R Z5551 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2446,(R Z6306 u80 80),Z2446,Z2446⟩,⟨Z3372,(R Z6980 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z942 20),(R Z4775 u8 8),(R Z7667 u88 88),(R u20 Z942 20)⟩,⟨(R Z1736 u36 36),(R (R Z5707 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),(R Z6452 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,Z7165,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R Z7236 u88 88),(R u1 Z11 1)⟩,⟨(R u20 Z1000 20),(R Z4817 u8 8),(R Z7689 u104 104),(R u20 Z1000 20)⟩,⟨(R u100 Z1852 100),Z5741,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2734,(R Z6488 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u100 Z174 100),Z3878,(R (R Z7424 u80 80) u88 88),(R u100 Z174 100)⟩,⟨Z1203,Z5235,Z7818,Z1203⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,⟨(R Z2888 u88 88),Z6634,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4362,(R Z7506 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z6815,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4614,Z7585,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z6350,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7308 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4842 u8 8),Z7713,(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z5806 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z6524,Z2774,Z2774⟩⟩,⟨⟨Z247,(R Z4014 u8 8),(R Z7442 u80 80),Z247⟩,⟨(R u93 Z1287 93),(R (R Z5257 u63 63) u127 127),Z7846,(R u93 Z1287 93)⟩,⟨Z2184,Z6012,Z2184,Z2184⟩,⟨Z2952,Z6678,Z2952,Z2952⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4417 u63 63) u127 127),Z7522,(R Z483 u12 12)⟩,⟨(R u60 Z1426 60),(R Z5482 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,Z6869,Z3304,Z3304⟩⟩,⟨⟨(R Z773 u80 80),Z4652,Z7625,(R Z773 u80 80)⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6392,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3533,(R Z7083 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7336 u88 88),(R u65 Z65 65)⟩,⟨Z1128,(R (R (R Z4875 u8 8) u63 63) u127 127),(R (R Z7747 u64 64) u104 104),Z1128⟩,⟨(R Z1971 u104 104),(R Z5833 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2803,Z6564,Z2803,Z2803⟩⟩,⟨⟨Z296,Z4204,(R (R Z7466 u80 80) u104 104),Z296⟩,⟨Z1342,(R Z5285 u103 103),Z1342,Z1342⟩,⟨Z2224,(R Z6054 u88 88),Z2224,Z2224⟩,⟨(R Z2996 u124 124),Z6729,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4469,(R Z7544 u104 104),(R Z537 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5508 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3327,(R Z6951 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z883,Z4716,(R Z7649 u88 88),Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5662 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R Z7114 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R (R Z7403 u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1158,(R (R (R Z4903 u8 8) u63 63) u127 127),Z7794,Z1158⟩,⟨Z2033,Z5864,Z2033,Z2033⟩,⟨Z2844,(R Z6604 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z332,(R (R Z4251 u63 63) u127 127),(R Z7489 u88 88),Z332⟩,⟨Z1368,Z5420,Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z6092,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3056 60),Z6795,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z595 76),Z4534,(R Z7565 u64 64),(R u76 Z595 76)⟩,⟨(R u93 Z1499 93),(R Z5559 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2459 u64 64),(R Z6314 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨Z982,(R Z4779 u8 8),(R (R Z7672 u64 64) u88 88),Z982⟩,⟨(R u100 Z1752 100),Z5720,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2614 113),(R Z6460 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7174,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7262,(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),(R Z4824 u8 8),Z7694,(R u20 Z1004 20)⟩,⟨(R u100 Z1859 100),Z5748,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3981 u8 8),(R (R Z7429 u80 80) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1210,Z5241,Z7824,Z1210⟩,⟨Z2152,Z5988,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),Z6647,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4368 u63 63) u127 127),(R Z7510 u88 88),(R u65 Z440 65)⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6155,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),(R (R Z6821 u88 88) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),(R Z4621 u103 103),Z7591,(R u14 (R Z694 u13 13) 14)⟩,⟨(R u29 Z1554 29),Z5601,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z6356 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7032,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7312 u104 104),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R Z4851 u8 8) u103 103),Z7719,(R u93 Z1088 93)⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨Z2778,Z6536,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z265 14),(R Z4027 u8 8),(R Z7448 u80 80),(R u14 Z265 14)⟩,⟨Z1304,Z5262,(R Z7851 u64 64),Z1304⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨(R u60 Z2962 60),(R Z6688 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4426,(R Z7531 u104 104),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6878,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z781 14),Z4668,Z7630,(R u14 Z781 14)⟩,⟨(R Z1629 u64 64),Z5641,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2527 49),(R Z6402 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,(R Z7087 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,Z7364,(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4879 u8 8) u103 103),Z7754,Z1140⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R Z2812 u63 63),(R Z6572 u104 104),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z300,Z4218,(R Z7471 u80 80),Z300⟩,⟨Z1348,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1348,Z1348⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨(R u60 Z3002 60),Z6742,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4510 u63 63) u127 127),Z7548,(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),Z6274,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,(R Z6959 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z927,(R (R Z4730 u63 63) u127 127),(R Z7653 u88 88),Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5687,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3593,Z7125,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R Z7407 u80 80),(R u65 Z117 65)⟩,⟨Z1172,Z5211,(R Z7800 u104 104),Z1172⟩,⟨(R (R Z2053 u8 8) u36 36),Z5875,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2852,(R Z6612 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z347,Z4318,(R Z7493 u104 104),Z347⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨(R u100 Z2279 100),Z6114,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3066 60),Z6800,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4550 u63 63) u127 127),(R (R Z7570 u88 88) u104 104),(R u76 Z605 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5566,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2473,(R (R Z6320 u80 80) u104 104),Z2473,Z2473⟩,⟨Z3412,Z6994,Z3412,Z3412⟩⟩,⟨⟨(R Z986 u84 84),(R Z4799 u8 8),(R Z7676 u88 88),(R Z986 u84 84)⟩,⟨Z1765,(R Z5725 u103 103),Z1765,Z1765⟩,⟨Z2628,(R Z6468 u88 88),Z2628,Z2628⟩,⟨Z3642,(R Z7200 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7293 u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z1008 20),(R Z4829 u8 8),Z7702,(R u20 Z1008 20)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5792 u103 103),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2762,(R Z6504 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z201 1),(R Z3990 u8 8),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u1 Z201 1)⟩,⟨(R u20 Z1219 20),Z5247,(R Z7829 u64 64),(R u20 Z1219 20)⟩,⟨Z2158,Z5996,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4385,(R Z7514 u104 104),(R u65 Z452 65)⟩,⟨Z1413,(R Z5473 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6164,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3197,(R Z6825 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z729,(R Z4628 u103 103),(R Z7608 u104 104),Z729⟩,⟨(R u29 Z1565 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7054,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7316,(R u1 Z40 1)⟩,⟨Z1107,(R Z4855 u8 8),Z7724,Z1107⟩,⟨Z1940,(R Z5819 u103 103),Z1940,Z1940⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨Z277,(R Z4044 u8 8),(R (R Z7453 u80 80) u104 104),Z277⟩,⟨Z1327,(R (R Z5267 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z2982,(R Z6700 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z512,Z4447,Z7535,Z512⟩,⟨(R u29 Z1468 29),Z5495,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6220,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6936 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R Z7636 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z5648,Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3551,Z7091,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7377,Z88⟩,⟨(R Z1144 u88 88),(R Z4887 u8 8),(R Z7762 u64 64),(R Z1144 u88 88)⟩,⟨Z1984,Z5848,Z1984,Z1984⟩,⟨(R Z2835 u127 127),Z6582,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z318,Z4228,(R Z7476 u80 80),Z318⟩,⟨Z1353,(R (R Z5297 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2242,(R Z6072 u104 104),Z2242,Z2242⟩,⟨Z3045,(R (R Z6781 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z547 76),Z4520,Z7552,(R u76 Z547 76)⟩,⟨(R u93 Z1491 93),Z5535,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R Z6294 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,(R Z6971 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z933 u84 84),(R Z4770 u8 8),(R (R Z7662 u88 88) u104 104),(R Z933 u84 84)⟩,⟨Z1712,(R (R Z5697 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,Z7154,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R (R Z7411 u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z1192,Z5216,(R Z7805 u104 104),Z1192⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R Z2862 u64 64),(R Z6618 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4336,Z7498,(R Z351 u103 103)⟩,⟨Z1389,(R (R Z5442 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u45 Z2297 45),(R Z6124 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6805 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4590 u103 103),(R Z7574 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6328 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3424,(R (R Z7015 u64 64) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4805 u8 8) u103 103),(R (R Z7681 u64 64) u88 88),(R u20 Z992 20)⟩,⟨(R Z1789 u36 36),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2666 100),(R Z6476 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3649,(R Z7207 u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R Z7229 u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z997 20),(R (R (R Z4812 u8 8) u63 63) u127 127),(R (R Z7686 u64 64) u88 88),(R u20 Z997 20)⟩,⟨(R u100 Z1846 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2714 113),(R Z6484 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z141,Z3875,(R Z7421 u80 80),Z141⟩,⟨(R Z1198 u88 88),Z5230,(R (R Z7811 u64 64) u104 104),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5970 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R (R Z6626 u64 64) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4353,(R Z7503 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1395,Z5450,Z1395,Z1395⟩,⟨(R u45 Z2307 45),Z6136,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6811,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4604,(R Z7580 u104 104),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1528 93),Z5591,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R Z6344 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3455,(R Z7021 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7305 u80 80),(R u65 Z28 65)⟩,⟨Z1042,(R Z4838 u8 8),(R Z7709 u104 104),Z1042⟩,⟨Z1871,Z5798,Z1871,Z1871⟩,⟨Z2771,Z6516,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R Z4005 u8 8),(R Z7438 u80 80),(R u65 Z232 65)⟩,⟨Z1278,Z5253,Z7838,Z1278⟩,⟨Z2181,Z6006,Z2181,Z2181⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z476 14),Z4402,Z7519,(R u14 Z476 14)⟩,⟨(R u60 Z1420 60),Z5479,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),(R Z6186 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z6834,Z3207,Z3207⟩⟩,⟨⟨Z767,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7618,Z767⟩,⟨(R u93 Z1590 93),Z5632,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6380,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,(R Z7080 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7332 u88 88),(R u65 Z62 65)⟩,⟨Z1117,(R Z4870 u8 8),Z7735,Z1117⟩,⟨Z1949,(R Z5826 u103 103),Z1949,Z1949⟩,⟨Z2790,Z6556,Z2790,Z2790⟩⟩,⟨⟨Z292,Z4194,(R (R Z7462 u80 80) u104 104),Z292⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨Z2211,Z6046,Z2211,Z2211⟩,⟨(R Z2993 u124 124),Z6724,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4466 u63 63) u127 127),(R Z7541 u104 104),(R Z533 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),Z6250,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R (R Z6945 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4705 u63 63) u127 127),(R Z7641 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5658,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6420 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3569,Z7101,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R (R Z7399 u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z1149,(R (R (R Z4897 u8 8) u63 63) u127 127),Z7785,Z1149⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨Z2840,Z6595,Z2840,Z2840⟩⟩,⟨⟨Z328,Z4246,(R Z7484 u80 80),Z328⟩,⟨Z1358,(R (R Z5306 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R Z2264 u12 12) u36 36),Z6082,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6792 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z4529,Z7559,Z564⟩,⟨(R u93 Z1496 93),Z5552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2453,(R Z6310 u80 80),Z2453,Z2453⟩,⟨Z3373,Z6982,Z3373,Z3373⟩⟩,⟨⟨Z962,(R (R Z4776 u8 8) u103 103),(R Z7668 u88 88),Z962⟩,⟨Z1737,(R Z5717 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R Z6454 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,Z7167,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R (R Z7237 u64 64) u88 88),(R u1 Z12 1)⟩,⟨(R u20 Z1001 20),(R (R Z4818 u8 8) u103 103),Z7690,(R u20 Z1001 20)⟩,⟨(R u100 Z1853 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2742,(R (R Z6490 u64 64) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3879,(R (R Z7425 u80 80) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1205,Z5238,Z7820,Z1205⟩,⟨Z2146,(R Z5982 u88 88),Z2146,Z2146⟩,⟨(R (R Z2889 u88 88) u104 104),Z6636,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R Z4365 u63 63) u127 127),(R Z7507 u88 88),Z406⟩,⟨Z1406,(R Z5456 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R Z6817 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z682 14),(R (R Z4618 u63 63) u127 127),(R Z7587 u64 64),(R u14 Z682 14)⟩,⟨(R u93 Z1535 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R Z7026 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7309,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z4847 u8 8),Z7715,(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5807,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,Z6528,Z2775,Z2775⟩⟩,⟨⟨(R u14 Z255 14),(R Z4016 u8 8),(R (R Z7443 u64 64) u80 80),(R u14 Z255 14)⟩,⟨(R u93 Z1292 93),Z5259,(R Z7847 u64 64),(R u93 Z1292 93)⟩,⟨Z2185,Z6014,Z2185,Z2185⟩,⟨(R u60 Z2958 60),Z6680,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4418 u63 63) u127 127),(R Z7523 u104 104),(R u76 Z488 76)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5483 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2331 45),(R Z6202 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z6871,Z3305,Z3305⟩⟩,⟨⟨(R Z774 u80 80),Z4654,Z7627,(R Z774 u80 80)⟩,⟨Z1623,(R (R Z5637 u63 63) u127 127),Z1623,Z1623⟩,⟨Z2522,Z6394,Z2522,Z2522⟩,⟨Z3534,Z7084,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7341 u88 88),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z4876 u8 8) u103 103),Z7748,Z1131⟩,⟨(R Z1972 u104 104),(R (R (R Z5834 u63 63) u103 103) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,(R Z6567 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z297 u78 78),Z4206,(R (R (R Z7467 u64 64) u80 80) u104 104),(R Z297 u78 78)⟩,⟨Z1344,(R Z5286 u103 103),Z1344,Z1344⟩,⟨Z2235,(R Z6056 u88 88),Z2235,Z2235⟩,⟨Z2997,Z6734,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z539 76),Z4470,(R (R Z7545 u64 64) u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6262 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,Z6952,Z3331,Z3331⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4718 u63 63) u127 127),(R Z7650 u88 88),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z7121,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7404 u80 80),(R u1 Z104 1)⟩,⟨Z1167,Z5208,(R Z7797 u104 104),Z1167⟩,⟨Z2038,(R (R Z5865 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2846,(R Z6606 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z334,(R (R Z4252 u63 63) u127 127),Z7490,Z334⟩,⟨Z1369,(R Z5423 u103 103),Z1369,Z1369⟩,⟨(R u100 Z2273 100),Z6096,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3060 60),Z6796,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4536,(R Z7566 u64 64),(R u76 Z599 76)⟩,⟨Z1500,(R Z5560 u103 103),Z1500,Z1500⟩,⟨(R Z2460 u64 64),(R Z6315 u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3385,Z6987,Z3385,Z3385⟩⟩,⟨⟨(R Z983 u84 84),(R Z4780 u8 8),(R Z7673 u88 88),(R Z983 u84 84)⟩,⟨(R u100 Z1753 100),Z5721,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2615 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,(R Z7176 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7278,(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z4825 u8 8) u63 63) u127 127),Z7695,(R u20 Z1005 20)⟩,⟨(R u100 Z1860 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2754,Z6498,Z2754,Z2754⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z3982 u8 8),(R (R Z7430 u80 80) u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z1212 20),Z5243,Z7825,(R u20 Z1212 20)⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨Z2893,Z6648,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R (R Z7511 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1410,Z5460,Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6156,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R Z6822 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),(R Z4624 u103 103),Z7599,(R u14 (R Z695 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z5602,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,Z7034,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7313,(R u1 Z37 1)⟩,⟨Z1091,(R Z4852 u8 8),Z7720,Z1091⟩,⟨Z1925,(R (R Z5813 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2780,(R Z6538 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z267 14),(R Z4030 u8 8),(R Z7450 u80 80),(R u14 Z267 14)⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),Z4434,Z7532,(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),Z5488,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2335 45),Z6214,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6881,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z787,(R (R Z4670 u63 63) u127 127),(R Z7631 u64 64),Z787⟩,⟨(R Z1630 u64 64),(R (R Z5642 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2528 49),(R Z6404 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3542,Z7088,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7367,(R u65 Z70 65)⟩,⟨Z1141,(R (R Z4881 u8 8) u103 103),Z7756,Z1141⟩,⟨(R Z1976 u104 104),(R (R Z5842 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2817,Z6576,Z2817,Z2817⟩⟩,⟨⟨Z314,Z4220,(R Z7472 u80 80),Z314⟩,⟨Z1349,Z5292,Z1349,Z1349⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨(R u60 Z3007 60),Z6750,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4511 u63 63) u127 127),Z7549,(R u76 Z544 76)⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6278,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4731 u63 63) u127 127),(R Z7658 u88 88),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5692 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3594,Z7126,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z7408 u80 80),(R u65 Z118 65)⟩,⟨Z1186,Z5213,(R Z7801 u104 104),Z1186⟩,⟨(R Z2054 u8 8),Z5919,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2853,(R Z6614 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z348 u103 103),Z4326,Z7494,(R Z348 u103 103)⟩,⟨Z1382,(R Z5435 u103 103),Z1382,Z1382⟩,⟨(R u76 Z2281 76),Z6118,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3067 60),Z6801,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4551 u63 63) u127 127),(R Z7571 u88 88),(R u76 Z606 76)⟩,⟨(R u29 Z1504 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u104 104),(R Z6322 u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3413,(R Z7009 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z988,(R Z4800 u8 8),(R (R Z7677 u64 64) u88 88),Z988⟩,⟨(R Z1786 u36 36),(R Z5726 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u60 (R u20 Z2643 20) 60),(R Z6470 u88 88),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩,⟨Z3644,(R (R Z7201 u64 64) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7295 u80 80) u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),(R (R Z4830 u8 8) u103 103),(R Z7705 u104 104),(R u20 Z1009 20)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5794 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2763,Z6508,Z2763,Z2763⟩⟩,⟨⟨(R Z218 u13 13),(R Z3992 u8 8),(R Z7434 u80 80),(R Z218 u13 13)⟩,⟨(R Z1225 u8 8),Z5249,Z7830,(R Z1225 u8 8)⟩,⟨Z2159,(R Z5998 u104 104),Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4386,Z7515,Z455⟩,⟨Z1414,Z5474,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R Z6826 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z746 u13 13),(R Z4633 u103 103),(R Z7609 u104 104),(R Z746 u13 13)⟩,⟨(R u29 Z1567 29),Z5618,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7068 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7317,(R u1 Z41 1)⟩,⟨Z1108,(R Z4857 u8 8),Z7725,Z1108⟩,⟨Z1943,(R Z5821 u103 103),Z1943,Z1943⟩,⟨Z2784,Z6548,Z2784,Z2784⟩⟩,⟨⟨Z283,(R (R (R Z4045 u8 8) u63 63) u127 127),(R Z7458 u80 80),Z283⟩,⟨Z1328,(R Z5277 u103 103),Z1328,Z1328⟩,⟨Z2199,Z6032,Z2199,Z2199⟩,⟨Z2989,Z6704,Z2989,Z2989⟩⟩,⟨⟨Z524,Z4450,Z7536,Z524⟩,⟨(R u29 Z1470 29),Z5497,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6231 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3316 u124 124),(R (R Z6938 u80 80) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4690 u63 63) u127 127),(R Z7637 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R (R Z5649 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,Z7092,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,Z7386,(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4888 u8 8) u63 63) u127 127),(R Z7769 u104 104),(R Z1145 u88 88)⟩,⟨Z1987,(R (R Z5849 u63 63) u127 127),Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z6584,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z320,Z4234,(R Z7477 u80 80),Z320⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6782 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4521 u103 103),Z7553,(R u76 Z548 76)⟩,⟨(R u93 Z1492 93),Z5536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z6298 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3355,(R (R Z6974 u88 88) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z934,(R Z4771 u8 8),(R (R Z7663 u88 88) u104 104),Z934⟩,⟨(R Z1733 u36 36),(R (R Z5701 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),(R Z6446 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,Z7155,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7412 u80 80),(R u65 Z128 65)⟩,⟨Z1193,Z5218,(R Z7806 u104 104),Z1193⟩,⟨(R u45 Z2084 45),Z5958,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2864 u64 64),(R Z6620 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),Z7499,(R Z352 u103 103)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R u45 Z2298 45),Z6126,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6806 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4592 u103 103),(R Z7575 u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5577,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6330 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3427,Z7016,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z993 20),(R Z4806 u8 8),(R Z7682 u88 88),(R u20 Z993 20)⟩,⟨(R u100 Z1799 100),Z5732,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6478 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3651,Z7209,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38689 ok38689)
