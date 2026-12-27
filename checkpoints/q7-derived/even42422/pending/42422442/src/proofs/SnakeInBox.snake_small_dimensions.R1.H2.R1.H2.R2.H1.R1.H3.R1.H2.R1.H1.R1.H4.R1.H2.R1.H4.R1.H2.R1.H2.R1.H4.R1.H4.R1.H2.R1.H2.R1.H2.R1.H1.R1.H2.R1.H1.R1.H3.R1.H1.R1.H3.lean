import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661971955796) (lf 57349) (lf 57349)) (node (lf 1044936280432230564) (lf 1153040260990173192) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 128107668906121) (lf 140204310323383)) (node (node (lf 13490004101) (lf 792718756500865044) (lf 13490004101) (lf 13490004101)) (node (lf 1089971177462849682) (lf 1153012774138593302) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 119311441748167) (lf 3326245)) (node (node (lf 117110136283269) (lf 1130512369127571492) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845495992472) (lf 17181818990) (lf 864792845495992472) (lf 864792845495992472)) (lf 14832803997) (lf 3187075)) (node (node (lf 1279055281468424204) (lf 140754334302278) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 141300197744825) (lf 1099008065946943576) (lf 141300197744825) (lf 141300197744825)) (lf 7449927719) (lf 139650862661696))) (node (node (node (lf 2483134469) (lf 1130522262853320712) (lf 2483134469) (lf 2483134469)) (node (lf 11068316686594672508964) (lf 1062958373106401292) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1826959) (lf 2089087)) (node (node (lf 94567463469188) (lf 747682760361295894) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447573) (lf 127554489745446) (lf 103916265447573) (lf 103916265447573)) (lf 9076770979996205891734) (lf 3277113)) (node (node (lf 118207768879251) (lf 1130531060959739942) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 1071986464827228198) (lf 2056371) (lf 2056371)) (lf 2089183) (lf 95667712540696)) (node (node (lf 999903581552459926) (lf 138005085782132) (lf 999903581552459926) (lf 999903581552459926)) (lf 125358554284229) (lf 1621353597059760200) (lf 105563317338136))) (node (node (node (lf 1006706695) (lf 1044920335097200652) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 101165002326036) (lf 1433647) (lf 1433647)) (lf 16309182611) (lf 17248813248)) (node (node (lf 783713206178758790) (lf 16845668388) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 130854232637496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441764505) (lf 3227975)) (node (node (lf 1253401) (lf 1071953478740197424) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 1153055656837546032) (lf 12953559221) (lf 12953559221)) (lf 942183) (lf 94568603549726)) (node (node (lf 1026919682631049348) (lf 90169080578056) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15503777927) (lf 140203773485231) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 1130511268139532302) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 1153049057888632852) (lf 1450033) (lf 1450033)) (lf 134704738771141) (lf 3244303)) (node (node (lf 83418980840614172431630340) (lf 2056428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 17181491270) (lf 31339772813337) (lf 31339772813337)) (lf 1810643) (lf 3490145)) (node (node (lf 119307280490633) (lf 1044942876092203076) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341855) (lf 1153040265016705092) (lf 8523341855) (lf 8523341855)) (lf 16443580645) (lf 105564793733166)) (node (node (lf 11879637129) (lf 7231916385199915925512) (lf 11879637129) (lf 11879637129)) (lf 110514274869385) (lf 2007157) (lf 105565196386356)))) (node (node (node (node (lf 1138821) (lf 1130485978969063432) (lf 1138821) (lf 1138821)) (node (lf 1044936280432214152) (lf 140753327161352) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1663115) (lf 1144050111280234678)) (node (node (lf 1006739467) (lf 1130511268542185492) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 1153022669743390742) (lf 64324987412517) (lf 64324987412517)) (lf 122610110881943) (lf 3260711)) (node (node (lf 7822230220957683957892) (lf 1071946881670430756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 7969885242734605287460) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8523620447) (lf 3416479)) (node (node (lf 990895282651873428) (lf 1071975468972752984) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 1099008067020685416) (lf 141300197695665) (lf 141300197695665)) (lf 16040927463) (lf 139651399532616))) (node (node (node (lf 9463472261) (lf 1130537656016338952) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 118756785979406) (lf 97318390243469) (lf 97318390243469)) (lf 14966907023) (lf 141304358953199)) (node (node (lf 1171471) (lf 1130504671606538262) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 107763951239216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332287348821) (lf 3350935)) (node (node (lf 118207768879239) (lf 1130537658029604902) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 8560172052492199690288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 193520556818520) (lf 1245208)) (node (node (lf 1315079681447600132) (lf 1130538762775740532) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 125358554259588) (lf 16040960235) (lf 6641602571436743295004))) (node (node (node (lf 1543626759) (lf 1130537656284774412) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 127553281785876) (lf 61026049777679) (lf 61026049777679)) (lf 48933972254741) (lf 3260675)) (node (node (lf 14161191059) (lf 16845766704) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 118760409858116) (lf 135802102669463) (lf 135802102669463)) (lf 123709622493385) (lf 3391821)) (node (node (lf 31337759301641) (lf 1130512370469748792) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1153030368606601272) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 109961766567966)) (node (node (lf 1324114368627269638) (lf 118756383326216) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57729259987013) (lf 17114718383) (lf 116559775957036))) (node (node (node (lf 7305658333200028598407) (lf 1130522263255973902) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 107762206408726) (lf 4362477613) (lf 4362477613)) (lf 121510330671253) (lf 3391773)) (node (node (lf 99516339626131) (lf 16509747227) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937331224) (lf 134154915053656) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1827027) (lf 3211625)) (node (node (lf 972861642219094152) (lf 1130537660042870852) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 140753327652932) (lf 17114341567) (lf 17114341567)) (lf 15906676933) (lf 139649654702126)) (node (node (lf 15637733513) (lf 1153022668803866632) (lf 15637733513) (lf 15637733513)) (lf 128107668906183) (lf 134705544077493) (lf 139650057355316)))) (node (node (node (node (lf 1204363) (lf 1130494775062216712) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 101164465455116) (lf 11611234443) (lf 11611234443)) (lf 22280699916) (lf 2089211)) (node (node (lf 11476787339) (lf 138004548190228) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 108862657576996) (lf 64325524299813) (lf 64325524299813)) (lf 135804116164807) (lf 3457325)) (node (node (lf 47830836387863) (lf 1130500274633703462) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 1153040262869221412) (lf 1548443) (lf 1548443)) (lf 8523603999) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 140754334449752) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1153027620231151792) (lf 16577847527) (lf 1835104))) (node (node (node (lf 10000375941) (lf 1130484879725854732) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 17181032462) (lf 130304812884133) (lf 130304812884133)) (lf 1835208) (lf 9445881521099197104318)) (node (node (lf 1215997190170861574) (lf 972862741730230294) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 15839133744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106505241) (lf 3506497)) (node (node (lf 118209782210711) (lf 1130511270421233712) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8560181059691454447664) (lf 4362575901) (lf 4362575901)) (lf 23623114840) (lf 95667980976156)) (node (node (lf 10773348927599370608644) (lf 1062930885046861832) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1468229558448218118) (lf 15906717924) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 10403037198) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 135249863294996) (lf 105015105872015) (lf 105015105872015)) (lf 12544308436063486623764) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 16845930564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 134153572876356) (lf 135801968320663) (lf 135801968320663)) (lf 1008925627905638600) (lf 3424597)) (node (node (lf 48929945329673) (lf 1130534360702631992) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 1153049060304551992) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 95669054717996)) (node (node (lf 15503581351) (lf 134149546344456) (lf 15503581351) (lf 15503581351)) (lf 57729259986953) (lf 24696913968) (lf 7896026214343152943150))) (node (node (node (lf 9740205143286557491204) (lf 1071941932995690510) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460909) (lf 15838920726) (lf 12953460909) (lf 12953460909)) (lf 9003002018649834406036) (lf 3359007)) (node (node (lf 99516339658901) (lf 2097403) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 130857453863016) (lf 101717107974297) (lf 101717107974297)) (lf 1728715) (lf 3285391)) (node (node (lf 972878684850651272) (lf 1130522267014070342) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 8781623065464292442182) (lf 12819226783) (lf 12819226783)) (lf 15369543845) (lf 1474612)) (node (node (lf 12416491657) (lf 1062957273326321672) (lf 12416491657) (lf 12416491657)) (lf 15638012101) (lf 1103514964915290292) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 882790748243132424) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 15838838796) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1827015) (lf 25502318652)) (node (node (lf 3020136461) (lf 1130538756333289492) (lf 3020136461) (lf 3020136461)) (node (lf 101716973740181) (lf 101166210285606) (lf 101716973740181) (lf 101716973740181)) (lf 135804116066455) (lf 3408183)) (node (node (lf 84023517438318590189256710) (lf 891803996086911014) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564827) (lf 1062957275339587622) (lf 1564827) (lf 1564827)) (lf 15101321375) (lf 3441023)) (node (node (lf 86441664369572064459407374) (lf 1099005862830047336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 5704851525) (lf 16577781927) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 1130494775330652172) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 140753327210510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309199059) (lf 17249059008)) (node (node (lf 96217938911367) (lf 1071941933532561430) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 108863999754296) (lf 65424767508519) (lf 65424767508519)) (lf 53332287234073) (lf 3293509)) (node (node (lf 7896026205551489900690) (lf 1130522265537675312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499765) (lf 1062968271127117872) (lf 499765) (lf 499765)) (lf 17248821469) (lf 109961632350236)) (node (node (lf 12148056197) (lf 6124994647185017716744) (lf 12148056197) (lf 12148056197)) (lf 127008023060679) (lf 15906668716) (lf 95668115193886))) (node (node (node (lf 11208302727) (lf 792718756098211854) (lf 11208302727) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 1153030366190682132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134704470319301) (lf 3260681)) (node (node (lf 46731190542357) (lf 16846094424) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 127556637229126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778323) (lf 3490139)) (node (node (lf 101715094462613) (lf 891820488761327684) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 1062958376864497732) (lf 4228309023) (lf 4228309023)) (lf 7852564549) (lf 109962706092076)) (node (node (lf 12416508069) (lf 7969732104954111623176) (lf 12416508069) (lf 12416508069)) (lf 57730333745161) (lf 16577880275) (lf 117659421818926))) (node (node (node (lf 110511187370119) (lf 10403086356) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148170899) (lf 17181098006) (lf 12148170899) (lf 12148170899)) (lf 65426915254343) (lf 3178789)) (node (node (lf 117110136316053) (lf 1130504672546062372) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 16376496244) (lf 12953526453) (lf 12953526453)) (lf 1663131) (lf 3195253)) (node (node (lf 1302683) (lf 1071965573368102982) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 140753327669318) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274567) (lf 139650191573046)) (node (node (lf 15637881009) (lf 1062958372837965832) (lf 15637881009) (lf 15637881009)) (lf 128106595131529) (lf 69826975031351) (lf 116561118134336))))) (node (node (node (node (node (lf 90119) (lf 139652204838996) (lf 90119) (lf 90119)) (node (lf 1044931881714614408) (lf 1153049057083326472) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 8560262138234951729288) (lf 140204310192311)) (node (node (lf 13490135177) (lf 1130500273425743892) (lf 13490135177) (lf 13490135177)) (node (lf 1482805) (lf 7305739397988488773654) (lf 1482805) (lf 1482805)) (lf 135804250415315) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 1130522264732368932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516157) (lf 135256305746036) (lf 516157) (lf 516157)) (lf 123160135106716) (lf 3219847)) (node (node (lf 10478020865789331144716) (lf 1044953871208480856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197744817) (lf 140753327816792) (lf 141300197744817) (lf 141300197744817)) (lf 7986798663) (lf 116561655005256))) (node (node (node (lf 2483200005) (lf 1130531058946473992) (lf 2483200005) (lf 2483200005)) (node (lf 11068316686594672508940) (lf 1062968268711198732) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1958031) (lf 1720444884563640414)) (node (node (lf 94568470126730) (lf 1130494776001740822) (lf 94568470126730) (lf 94568470126730)) (node (lf 101716973625493) (lf 135251071254566) (lf 101716973625493) (lf 101716973625493)) (lf 9076798002144061472918) (lf 3359035)) (node (node (lf 87421443301511) (lf 138004548337702) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 140753327407142) (lf 1400987) (lf 1400987)) (lf 1826975) (lf 98966247473176)) (node (node (lf 999903581552459918) (lf 1130537662861443182) (lf 999903581552459918) (lf 999903581552459918)) (lf 116561655931012) (lf 15638257865) (lf 7822320290746845429784))) (node (node (node (lf 1543577607) (lf 138004548124684) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 107762072190996) (lf 26941189316623) (lf 26941189316623)) (lf 1089988771796639890) (lf 3162371)) (node (node (lf 1543675923) (lf 11141341222) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 135252279214136) (lf 105015777091735) (lf 105015777091735)) (lf 123709622509769) (lf 3260743)) (node (node (lf 13745439023113) (lf 1130537658700693552) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 1153029269094957112) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 95668115193886)) (node (node (lf 1368103) (lf 101164197019656) (lf 1368103) (lf 1368103)) (lf 1035945575462789254) (lf 16040943791) (lf 9371909846634584522782))) (node (node (node (lf 11208417415) (lf 891797947900542990) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 1153055654958497812) (lf 35737416622125) (lf 35737416622125)) (lf 119311307415701) (lf 3277077)) (node (node (lf 86321931657363) (lf 15973179502) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 127557845188696) (lf 35737953558553) (lf 35737953558553)) (lf 1810635) (lf 3514795)) (node (node (lf 119309428007061) (lf 138004548583492) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 1062977068562448452) (lf 12953575607) (lf 12953575607)) (lf 15638241477) (lf 109962840309806)) (node (node (lf 15637815463) (lf 7969786148149640167432) (lf 15637815463) (lf 15637815463)) (lf 14564270279) (lf 7852433461) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204357) (lf 10402988040) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1153055654153191432) (lf 1400875) (lf 1400875)) (lf 15772246155) (lf 1112522164304265398)) (node (node (lf 9597722763) (lf 1130512368053829652) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1153030366324899862) (lf 31339638464533) (lf 31339638464533)) (lf 135804250415303) (lf 3309863)) (node (node (lf 7822230220957885309060) (lf 1130537657895387172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1062958374717014052) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3441021)) (node (node (lf 990895282651873420) (lf 1130534362850115672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 140753462198382) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577798375) (lf 1736788))) (node (node (node (lf 10000343173) (lf 1130538755527983112) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 127552879132686) (lf 130304007577765) (lf 130304007577765)) (lf 16040648847) (lf 141304358953151)) (node (node (lf 9961448981879698046982) (lf 882790749182656534) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 108863462883376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 48934106603593) (lf 3375425)) (node (node (lf 118209782161559) (lf 1130538757541249062) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9002893910262034235440) (lf 1548349) (lf 1548349)) (lf 193520556818520) (lf 139648178307096)) (node (node (lf 1315106070263595045) (lf 140754334695542) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1630279) (lf 15906726091) (lf 94568469331996))) (node (node (node (lf 2617368583) (lf 1130484879860072462) (lf 2617368583) (lf 2617368583)) (node (lf 97318524510375) (lf 15838904340) (lf 97318524510375) (lf 97318524510375)) (lf 64327403610133) (lf 3350935)) (node (node (lf 12013723795) (lf 12349300792) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 127556503011396) (lf 135801968418983) (lf 135801968418983)) (lf 123709622493337) (lf 3457357)) (node (node (lf 48929945346057) (lf 1130522266074546232) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 1062968271663988792) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 116558836432926)) (node (node (lf 1324114369164140550) (lf 127552476479496) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 40136939708425) (lf 1144045712696983726) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 1044920335231418382) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 108861718052886) (lf 11879702701) (lf 11879702701)) (lf 134704470204565) (lf 3473693)) (node (node (lf 117108525670547) (lf 16510050422) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937314840) (lf 135254426697816) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1827019) (lf 3260777)) (node (node (lf 972878684850667668) (lf 1130538759554515012) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 1153055658179723332) (lf 12819292335) (lf 12819292335)) (lf 15906676901) (lf 105565196386356)) (node (node (lf 12416589989) (lf 7305793433487435923464) (lf 12416589989) (lf 12416589989)) (lf 119310502125705) (lf 134706416615636) (lf 105565330604086)))) (node (node (node (node (lf 80273610948740) (lf 792718755695558664) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 107761535320076) (lf 15772000427) (lf 15772000427)) (lf 1663175) (lf 2056435)) (node (node (lf 7453250302387237781643) (lf 1071941933398343700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 118758262374436) (lf 64324987297813) (lf 64324987297813)) (lf 118211661586583) (lf 3506477)) (node (node (lf 47832447000599) (lf 1130504672680280102) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1062977066414964772) (lf 2056381) (lf 2056381)) (lf 15101321431) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 138004548878440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1153027620231119024) (lf 16040911047) (lf 2080894))) (node (node (node (lf 11074117765) (lf 10403020812) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1062957273728974862) (lf 130303739076749) (lf 130303739076749)) (lf 1728595) (lf 9408965512754617893054)) (node (node (lf 96217938911371) (lf 1130522263792844822) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 135251742343216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287332425) (lf 3522881)) (node (node (lf 118209782145159) (lf 891809493645049904) (lf 118209782145159) (lf 118209782145159)) (node (lf 532541) (lf 1062958375522320432) (lf 532541) (lf 532541)) (lf 15101321433) (lf 98966515908636)) (node (node (lf 12148121765) (lf 1153002877594271752) (lf 12148121765) (lf 12148121765)) (lf 12027736550504451858438) (lf 130307833233580) (lf 7822320292945868685340))) (node (node (node (lf 4765048839) (lf 738675560569667598) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 17181081620) (lf 131403384938639) (lf 131403384938639)) (lf 12544308434414017740820) (lf 3547567)) (node (node (lf 1220629) (lf 13288824902) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 135253084520516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1008925627905638552) (lf 3178841)) (node (node (lf 48932092846101) (lf 1130537659237564472) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 1153055657374416952) (lf 4362592287) (lf 4362592287)) (lf 7852597349) (lf 98967589650476)) (node (node (lf 15503515783) (lf 135249057988616) (lf 15503515783) (lf 15503515783)) (lf 57730333745221) (lf 7986913395) (lf 100067235512366))) (node (node (node (lf 1188989885655097350) (lf 1130534357884059662) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 105564995961004) (lf 130851950936086) (lf 105564995961004) (lf 105564995961004)) (lf 9002984002601856041108) (lf 3408159)) (node (node (lf 117108525703317) (lf 1130494776941264932) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526455) (lf 134155988795496) (lf 12953526455) (lf 12953526455)) (lf 2056403) (lf 3408241)) (node (node (lf 237595) (lf 1044943975603830854) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 9076770970644182138950) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 139650057355316)) (node (node (lf 15637880997) (lf 1153029265873731592) (lf 15637880997) (lf 15637880997)) (lf 13490495625) (lf 1103514964915290292) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 1130511267736879112) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 135249326424076) (lf 1417261) (lf 1417261)) (lf 1958087) (lf 25502318652)) (node (node (lf 95118293049483) (lf 16845553686) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025331) (lf 107763280150566) (lf 134702591025331) (lf 134702591025331)) (lf 9076798002144061571270) (lf 3424567)) (node (node (lf 84023517546404981246148614) (lf 1130512369261789222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 7969885243834116915238) (lf 2056383) (lf 2056383)) (lf 1827031) (lf 3506559)) (node (node (lf 105014031999119) (lf 1108013062084804712) (lf 105014031999119) (lf 105014031999119)) (lf 11953940565910847266820) (lf 15503777959) (lf 7379508360984463310872))) (node (node (node (lf 13221798021) (lf 792718755963994124) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 82473304375316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 141304291655872)) (node (node (lf 10671480967) (lf 1130534358420930582) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 118759604551736) (lf 65424767508503) (lf 65424767508503)) (lf 12691760790363645214744) (lf 3342661)) (node (node (lf 7896026202252887867526) (lf 1044931880975925296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 1153040263674527792) (lf 4094009373) (lf 4094009373)) (lf 17248821465) (lf 116558702215196)) (node (node (lf 15369412773) (lf 7305586267904576503816) (lf 15369412773) (lf 15369412773)) (lf 118210990497927) (lf 1957999) (lf 100066161770526))) (node (node (node (lf 13355786375) (lf 1130500273023090702) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 1062968269248069652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 117112149942421) (lf 3293449)) (node (node (lf 46732801155093) (lf 15570526312) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 15839313990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 680011) (lf 3318163)) (node (node (lf 119307280507029) (lf 1130512371275055172) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341879) (lf 1153030369411907652) (lf 8523341879) (lf 8523341879)) (lf 7852564517) (lf 1409068)) (node (node (lf 11208532105) (lf 1062939681140015112) (lf 11208532105) (lf 11208532105)) (lf 13490512069) (lf 16577880243) (lf 139649654702126))) (node (node (node (lf 13490004103) (lf 16845537300) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 6789140491931134230550) (lf 16308936883) (lf 16308936883)) (lf 48934106488855) (lf 3195173)) (node (node (lf 99516339626117) (lf 882795697320525860) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 16510713974) (lf 106115288703129) (lf 106115288703129)) (lf 9224371956932425629850) (lf 3277173)) (node (node (lf 1269907) (lf 1130534361642156102) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 1062977069904625752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274535) (lf 109964048269376)) (node (node (lf 15637815433) (lf 1153030365385375752) (lf 15637815433) (lf 15637815433)) (lf 15638143177) (lf 140204310421719) (lf 139650862661696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130481580922486792) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1044936279761125512) (lf 1071986462813962248) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1663051) (lf 1144050111280365782)) (node (node (lf 900803497552822404) (lf 1130504671472320532) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 7969822184643240591382) (lf 31339638579237) (lf 31339638579237)) (lf 119311441748119) (lf 3211559)) (node (node (lf 7822230220957885309074) (lf 1044925283906158628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 17181868148) (lf 516147) (lf 516147)) (lf 1826911) (lf 3375485)) (node (node (lf 846763051944411276) (lf 1130531064315183192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 1153055659521900632) (lf 106115557171377) (lf 106115557171377)) (lf 7986798631) (lf 117661166649416))) (node (node (node (lf 4630683653) (lf 138004548091912) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 101164599672846) (lf 97318390292621) (lf 97318390292621)) (lf 16040681671) (lf 1720444884563509310)) (node (node (lf 774704907278172292) (lf 792718756635082774) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 17181229094) (lf 134702591025317) (lf 134702591025317)) (lf 9076798001593970114710) (lf 3391803)) (node (node (lf 100615985504407) (lf 1071947981182058534) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 7305793455477668479024) (lf 2056363) (lf 2056363)) (lf 17114587295) (lf 109961363914776)) (node (node (lf 8191210140077751713934) (lf 1130538762373087342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125357748953220) (lf 15638241481) (lf 109961363914776))) (node (node (node (lf 2617319431) (lf 1071941932861472780) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 108861583835156) (lf 61026184060967) (lf 61026184060967)) (lf 1744981) (lf 3187075)) (node (node (lf 10134659219) (lf 16845684774) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 17181376568) (lf 101717107859607) (lf 101717107859607)) (lf 123709622509721) (lf 3293511)) (node (node (lf 31337759301653) (lf 1130538758212337712) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 7969885253729721565240) (lf 12953559197) (lf 12953559197)) (lf 1925349) (lf 100066161770526)) (node (node (lf 1324087980348203014) (lf 107761266884616) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1646665) (lf 17114718439) (lf 98967589650476))) (node (node (node (lf 13355901063) (lf 1130512367651176462) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 90170020102166) (lf 3288719405) (lf 3288719405)) (lf 134704738771093) (lf 3162391)) (node (node (lf 99516071190675) (lf 16846274670) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 15839461464) (lf 35737953542169) (lf 35737953542169)) (lf 2056413) (lf 3539297)) (node (node (lf 119309428007049) (lf 1071964473856475204) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 1153049061109858372) (lf 12953575599) (lf 12953575599)) (lf 15638241445) (lf 117659421818926)) (node (node (lf 12416508041) (lf 8560081958509419560968) (lf 12416508041) (lf 12416508041)) (lf 15638012103) (lf 13724904574675183108148) (lf 109963242962996)))) (node (node (node (node (lf 1138823) (lf 16845438984) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 81373255860236) (lf 3154485291) (lf 3154485291)) (lf 22280749124) (lf 1144050110474928310)) (node (node (lf 11476770955) (lf 1130522263658627092) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1153040261929697302) (lf 64325255864357) (lf 64325255864357)) (lf 119311441649815) (lf 3326247)) (node (node (lf 1237015) (lf 1130538757407031332) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1153030367264423972) (lf 1548467) (lf 1548467)) (lf 8523604055) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 1130537661385048152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 140753864851572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638257863) (lf 139652204838996))) (node (node (node (lf 11074084997) (lf 140754333794312) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 15838855182) (lf 103915728511117) (lf 103915728511117)) (lf 1071978770662473870) (lf 9445881521099734106334)) (node (node (lf 1215997189164187654) (lf 1130511268676403222) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759956) (lf 118759067680816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48934106603545) (lf 3408193)) (node (node (lf 118208171532435) (lf 1130504673351368752) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 1153029268558086192) (lf 4362575925) (lf 4362575925)) (lf 193520556818520) (lf 86871887822876)) (node (node (lf 1315106069726666756) (lf 1062927586511929352) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1468229559387750471) (lf 16040943787) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 698140415144149006) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155303) (lf 130851816718356) (lf 105015240155303) (lf 105015240155303)) (lf 64327135043605) (lf 3416479)) (node (node (lf 14161207443) (lf 16845832248) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 15839297604) (lf 135801968418967) (lf 135801968418967)) (lf 119311307448473) (lf 3490125)) (node (node (lf 48932092846103) (lf 1130531062167699512) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 9076770962947600744504) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 1294366)) (node (node (lf 12282355879) (lf 15838806024) (lf 12282355879) (lf 12282355879)) (lf 57730333745223) (lf 7449944113) (lf 98967723868206))) (node (node (node (lf 1188963496369373188) (lf 1130531059349127182) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751783085) (lf 118757322850326) (lf 106114751783085) (lf 106114751783085)) (lf 9003002018649834406084) (lf 3490077)) (node (node (lf 117110136283283) (lf 16846340214) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 17181638744) (lf 106115288719541) (lf 106115288719541)) (lf 2056415) (lf 3309929)) (node (node (lf 7969822186296669536392) (lf 140754334285892) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 8560262136579375169606) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 109963242962996)) (node (node (lf 11879620745) (lf 7969876220142187741192) (lf 11879620745) (lf 11879620745)) (lf 128106595147913) (lf 134706416615604) (lf 7896107283534492270646)))) (node (node (node (node (lf 1089541) (lf 1130500272620437512) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 118756651761676) (lf 11745452171) (lf 11745452171)) (lf 1958091) (lf 2056427)) (node (node (lf 1155085) (lf 1130534358286712852) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 135250937036836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116164759) (lf 3424565)) (node (node (lf 30238650327059) (lf 882796796832153638) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 140753327390756) (lf 1564851) (lf 1564851)) (lf 1843423) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 1071984265065775208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1153027620096901296) (lf 16040911015) (lf 7379400274593406222360))) (node (node (node (lf 13221601413) (lf 738675560435449868) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1062968268845416462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5839167571) (lf 141304358772929)) (node (node (lf 10671480971) (lf 1044920335768289302) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 17181311024) (lf 1499191) (lf 1499191)) (lf 53332287332377) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 1130512369932877872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 9002902917461288992816) (lf 4094074925) (lf 4094074925)) (lf 17248821471) (lf 100066027552796)) (node (node (lf 11611185285) (lf 82472499068936) (lf 11611185285) (lf 11611185285)) (lf 1468229559387742214) (lf 15906717868) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 747682759824424974) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 1153022669609173012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311307530437) (lf 3178761)) (node (node (lf 29139004465171) (lf 16845946950) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 17181474884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 977398781112287384) (lf 3277145)) (node (node (lf 48932092846089) (lf 1130538758749208632) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 7969885260326791331908) (lf 8523358271) (lf 8523358271)) (lf 7047258181) (lf 100067101294636)) (node (node (lf 1035927981531652230) (lf 17180983304) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 48933166948361) (lf 16577896691) (lf 109962840309806))) (node (node (node (lf 1188989885655097348) (lf 1130537656418992142) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3691421747) (lf 134150485868566) (lf 3691421747) (lf 3691421747)) (lf 9003002018649834291348) (lf 3490079)) (node (node (lf 99516071190661) (lf 792723704772952100) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 135255500439656) (lf 106115288719513) (lf 106115288719513)) (lf 1728667) (lf 3457393)) (node (node (lf 253979) (lf 1130531063107223622) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 1153040265150922822) (lf 17114325151) (lf 17114325151)) (lf 7449944167) (lf 105565330604086)) (node (node (lf 15637717129) (lf 7969885227341442498568) (lf 15637717129) (lf 15637717129)) (lf 128107668906181) (lf 134705476960436) (lf 9371909859828724056118)))) (node (node (node (node (lf 4630585349) (lf 891797947497889800) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 17181016076) (lf 24741897609229) (lf 24741897609229)) (lf 1630351) (lf 3113020)) (node (node (lf 95118293049477) (lf 738675561106538518) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 108862791794726) (lf 99517816152213) (lf 99517816152213)) (lf 8191327264458147414166) (lf 3178809)) (node (node (lf 87421443301523) (lf 1130522264866586662) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1062968270456029222) (lf 1466539) (lf 1466539)) (lf 17114587351) (lf 3539327)) (node (node (lf 855771350710796430) (lf 1130538761970434152) (lf 855771350710796430) (lf 855771350710796430)) (lf 117111478853765) (lf 9076870068535266164902) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 882790748511567884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 90169885884436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309215443) (lf 141304291655872)) (node (node (lf 11745222791) (lf 1130538756467507222) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 127555697705016) (lf 65424633159703) (lf 65424633159703)) (lf 123709622509781) (lf 3162439)) (node (node (lf 7896026205551489900678) (lf 1130531061630828592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499757) (lf 1153049059767681072) (lf 499757) (lf 499757)) (lf 1153045214564942040) (lf 1277980)) (node (node (lf 99517413499013) (lf 1062931984558505992) (lf 99517413499013) (lf 99517413499013)) (lf 15503909063) (lf 8523735087) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 1130504671069667342) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 1153040261795479572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121510599237829) (lf 3326217)) (node (node (lf 29139004465157) (lf 16846225512) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 134153707094086) (lf 1515577) (lf 1515577)) (lf 1558297153620230170) (lf 3375457)) (node (node (lf 119307280507017) (lf 972885282054144068) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 8560262135479863541828) (lf 4228243487) (lf 4228243487)) (lf 6778560549) (lf 139649520484396)) (node (node (lf 15637733541) (lf 7305658325498614562824) (lf 15637733541) (lf 15637733541)) (lf 119310502125765) (lf 16309182643) (lf 7379517383576880857140))) (node (node (node (lf 10268778629) (lf 1130493676355878932) (lf 10268778629) (lf 10268778629)) (node (lf 12282388627) (lf 7969732112650693017622) (lf 12282388627) (lf 12282388627)) (lf 65426915254295) (lf 3260709)) (node (node (lf 117108525670533) (lf 1130511269615927332) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 2097388) (lf 12416622745) (lf 12416622745)) (lf 15101305045) (lf 3252619)) (node (node (lf 1269899) (lf 1130537660177088582) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 1153049062452035672) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231) (lf 116561118134336)) (node (node (lf 15637880969) (lf 8560262102494514708488) (lf 15637880969) (lf 15637880969)) (lf 14564270217) (lf 140204310421687) (lf 117661166649416))))) (node (node (node (node (node (lf 1106053) (lf 1130484879457419272) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230536) (lf 1099008060578234376) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1925323) (lf 1144050111280365750)) (node (node (lf 1138699) (lf 882790749048438804) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 9076626829067826954262) (lf 64325255864371) (lf 64325255864371)) (lf 122610110881991) (lf 3227943)) (node (node (lf 7822230218758660702340) (lf 138004548321316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 7969822192339821985828) (lf 516139) (lf 516139)) (lf 6510338135) (lf 3391869)) (node (node (lf 990878240020267148) (lf 138004548747352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728441) (lf 1071986469256413288) (lf 141300197728441) (lf 141300197728441)) (lf 6912794663) (lf 1638472))) (node (node (node (lf 4630814725) (lf 1130534357481406472) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 107761669537806) (lf 130303739125925) (lf 130303739125925)) (lf 13624729743) (lf 1720444884026638398)) (node (node (lf 94568470126724) (lf 1130500273559961622) (lf 94568470126724) (lf 94568470126724)) (node (lf 134702322458773) (lf 101166881374256) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 3522875)) (node (node (lf 118208171548823) (lf 1130534359494672422) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 7969876242132420296752) (lf 2056347) (lf 2056347)) (lf 1843297) (lf 116558433779736)) (node (node (lf 1351717) (lf 140754334629998) (lf 1351717) (lf 1351717)) (lf 1026937276696404100) (lf 128108541542600) (lf 139648178307096))) (node (node (node (lf 4764803079) (lf 1130534357749841932) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 118757188632596) (lf 61026184060943) (lf 61026184060943)) (lf 64327403610181) (lf 3227907)) (node (node (lf 12013707411) (lf 11812429872) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 108864805060676) (lf 135802102669479) (lf 135802102669479)) (lf 119311441666201) (lf 3342663)) (node (node (lf 48929945346069) (lf 1130511270958104632) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 9076689898154307928120) (lf 12685058221) (lf 12685058221)) (lf 1990885) (lf 105563719991326)) (node (node (lf 1324114369164197927) (lf 108860778528776) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 48933166964805) (lf 16040911023) (lf 105564659515436))) (node (node (node (lf 13356032135) (lf 972862741193359374) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 101165136543766) (lf 4362477615) (lf 4362477615)) (lf 134705007206597) (lf 3277079)) (node (node (lf 117108257235091) (lf 16846323828) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405154423445291032) (lf 130856380121176) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1810587) (lf 3178857)) (node (node (lf 828746454143238280) (lf 1130534361507938372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 1099008064604766276) (lf 12953575583) (lf 12953575583)) (lf 16443613413) (lf 1425454)) (node (node (lf 15637880999) (lf 9002803816279254106120) (lf 15637880999) (lf 15637880999)) (lf 13490512009) (lf 134706483601589) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 1130493675550572552) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1062930885315297292) (lf 11745468587) (lf 11745468587)) (lf 182523896823820) (lf 9372058511608756486326)) (node (node (lf 13624254603) (lf 1044920335634071572) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 101166076067876) (lf 64325255864341) (lf 64325255864341)) (lf 135804250415255) (lf 3375405)) (node (node (lf 30238650343447) (lf 792724804284579878) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 1062968270321811492) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3506557)) (node (node (lf 1302559) (lf 1130538760896692312) (lf 1302559) (lf 1302559)) (lf 1153027620231151800) (lf 15638257831) (lf 1753174))) (node (node (node (lf 13221568645) (lf 698136016963354636) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 135249460641806) (lf 130304007577741) (lf 130304007577741)) (lf 1843401) (lf 9445881521099733975230)) (node (node (lf 1215997190170861578) (lf 1130512368188047382) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9002839869819446395028) (lf 127555160834096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287348761) (lf 3440961)) (node (node (lf 118208171532423) (lf 882802294390292528) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7969885249331675054128) (lf 4362575917) (lf 4362575917)) (lf 23623114846) (lf 94568469331996)) (node (node (lf 1315106070263537668) (lf 81372987424776) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1468220762355195910) (lf 9224444023324234301610) (lf 7379508363183486566428))) (node (node (node (lf 2617434119) (lf 1130485979371716622) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 134150351650836) (lf 131403519221927) (lf 131403519221927)) (lf 12544182333624451366932) (lf 3482023)) (node (node (lf 14161436819) (lf 13154607172) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 130855037943876) (lf 135802505322663) (lf 135802505322663)) (lf 123709622395033) (lf 3391829)) (node (node (lf 31337759285257) (lf 138004548485176) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 1153040264211398712) (lf 4362592311) (lf 4362592311)) (lf 133056612319460) (lf 139648580960286)) (node (node (lf 11745419399) (lf 130851011411976) (lf 11745419399) (lf 11745419399)) (lf 48933166964745) (lf 24696963120) (lf 7379517380278345973806))) (node (node (node (lf 1188989884648439812) (lf 138004548141070) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953460911) (lf 127553416003606) (lf 12953460911) (lf 12953460911)) (lf 8117540287063797563540) (lf 3522845)) (node (node (lf 86321931657349) (lf 2097307) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639157) (lf 15839592552) (lf 12416639157) (lf 12416639157)) (lf 1826971) (lf 3342697)) (node (node (lf 972878684850667656) (lf 972886381565771846) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325175) (lf 1062968272603512902) (lf 17114325175) (lf 17114325175)) (lf 16443547813) (lf 116560312827956)) (node (node (lf 15637815461) (lf 8560172030501967134728) (lf 15637815461) (lf 15637815461)) (lf 14564270277) (lf 134706416484532) (lf 109963377180726)))) (node (node (node (node (lf 872488965) (lf 1130504670667014152) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 127552744914956) (lf 15771984011) (lf 15771984011)) (lf 1663119) (lf 3113076)) (node (node (lf 1946263557) (lf 1130537656821645332) (lf 1946263557) (lf 1946263557)) (node (lf 101716973740197) (lf 17181212708) (lf 101716973740197) (lf 101716973740197)) (lf 135804653068487) (lf 3359031)) (node (node (lf 47832447049751) (lf 1130511269750145062) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 9002803832771928522790) (lf 1564843) (lf 1564843)) (lf 17114603743) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 1130534363923857512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1613893) (lf 16577781959) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 747682759690207244) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 1062977064938569742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430150867) (lf 17249059040)) (node (node (lf 11745222795) (lf 1130531059885998102) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 107764488110136) (lf 31339772698647) (lf 31339772698647)) (lf 48933972287513) (lf 3195205)) (node (node (lf 7895918115861830975622) (lf 972874286937866288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 8560262124484747264048) (lf 4094074909) (lf 4094074909)) (lf 15101305049) (lf 105563585773596)) (node (node (lf 15369347237) (lf 6051207670890045292552) (lf 15369347237) (lf 15369347237)) (lf 14430052551) (lf 130307833233580) (lf 94568603549726))) (node (node (node (lf 10134560903) (lf 1130494775464869902) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 7969885233938512265236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307530389) (lf 3211529)) (node (node (lf 29139004497941) (lf 14496784472) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 118760544075846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1008925627771322520) (lf 3359067)) (node (node (lf 84122774184073) (lf 140754334187576) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 8560181070686570725444) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 105564659515436)) (node (node (lf 11879637157) (lf 6789140484234552836104) (lf 11879637157) (lf 11879637157)) (lf 57729259970569) (lf 16443662515) (lf 116559910174766))) (node (node (node (lf 10268778631) (lf 1130538755930636302) (lf 10268778631) (lf 10268778631)) (node (lf 12282405043) (lf 135249997512726) (lf 12282405043) (lf 12282405043)) (lf 1761367) (lf 3522847)) (node (node (lf 117108257235077) (lf 828752501791981604) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 17181769832) (lf 12416639129) (lf 12416639129)) (lf 2056395) (lf 3482023)) (node (node (lf 1286299) (lf 138004548599878) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 1153049061244076102) (lf 1581121) (lf 1581121)) (lf 7986815079) (lf 1490998)) (node (node (lf 12416589961) (lf 8560181037701221892104) (lf 12416589961) (lf 12416589961)) (lf 119310502109321) (lf 2023543) (lf 109964048269376)))) (node (node (node (node (lf 1409392645) (lf 1130512367248523272) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1062950676524892172) (lf 26941055082509) (lf 26941055082509)) (lf 1958111) (lf 25502318652)) (node (node (lf 85771370446980) (lf 1130493676490096662) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702322573461) (lf 118758396592166) (lf 134702322573461) (lf 134702322573461)) (lf 9076798002144061571222) (lf 3211577)) (node (node (lf 100615582834835) (lf 1044926383417786406) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 1062977066549182502) (lf 1466523) (lf 1466523)) (lf 14967038111) (lf 85772107743256)) (node (node (lf 999886538786652302) (lf 138004683128942) (lf 999886538786652302) (lf 999886538786652302)) (lf 125908377182341) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 891797947766325260) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 91269397528596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430134419) (lf 141304291655872)) (node (node (lf 11745353871) (lf 11007123492) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 15839199288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 119311441764553) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 138004548419632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499741) (lf 140753327489072) (lf 499741) (lf 499741)) (lf 843877) (lf 139648446742556)) (node (node (lf 125906229502117) (lf 1153003977105915912) (lf 125906229502117) (lf 125906229502117)) (lf 14430036103) (lf 17114718443) (lf 116558836432926))) (node (node (node (lf 11208351879) (lf 882790748645785614) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1062977065341222932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121510599237781) (lf 3162383)) (node (node (lf 46732801187861) (lf 1933467) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 135253218738246) (lf 35737953558581) (lf 35737953558581)) (lf 1827037) (lf 3408225)) (node (node (lf 119309428007063) (lf 1130522266879852612) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341871) (lf 1062968272469295172) (lf 8523341871) (lf 8523341871)) (lf 15906709733) (lf 100067235512366)) (node (node (lf 12416589991) (lf 1062940780651659272) (lf 12416589991) (lf 12416589991)) (lf 128106595147973) (lf 9224480056519836713138) (lf 100067638165556))) (node (node (node (lf 110511187370117) (lf 1130494775867523092) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308953267) (lf 7305658333195195957270) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3309861)) (node (node (lf 117110136348821) (lf 891802896575283236) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 135255903092846) (lf 12953526425) (lf 12953526425)) (lf 15101304989) (lf 3449251)) (node (node (lf 1279055281468424212) (lf 1130538759688732742) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187619047702576) (lf 1071986468182671448) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927751) (lf 1572928)) (node (node (lf 828759099600830600) (lf 1062968268442763272) (lf 828759099600830600) (lf 828759099600830600)) (lf 15638012041) (lf 140204310323415) (lf 139651399532616))))))
set_option maxRecDepth 524288 in
private def p21095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33d2165c2cb059e0ca22c2c04500eb1614641407380e6000403a4d0787be169a682c01d0735307e0ac8c1e98d3161c63246b798d21ada681c01d19b933fe01c8cfe9a03161c0e54cff87ea0e9a638c149056e31c40394cfd8486072267dc6c519d2072267cc65d19ef1aa43638c7c99eb160c23c83b299e70dd42928c3c99e31bb42d04cef856e0a3c676c69d197508b6380865500e108961168225065133ae5f886be8b8317043464ce98db61a2a673c5910c5232442a685ca89131224242c48509f533962d08ce398a21b9a670c2450391337e2d9854d0bd533762ac84470735170635486c70761128e30385c10a9d128625084e90945336e2608cd9886e127a66bc5d50ada153a66ac4490735334e26b83b709a533462b6846118b5333e15e8cba999b160c23f83b2999732bc02386ed199301c432dc6db0cb5331e2cb82db80b60f0a16cc2d9062a0b6a662c029191d1bf609d800b01091a1e34386618dfa1982661c54b198312341e14cbf8016001c09a4cbd800e04da65dc57b009e072a65cc0c3028a0adc0e5811b0d120ace3788666855f0acc18682ae996f05d428483610c4a19d40ca4cb58a360edc24d4cb381e614042384bf786e62fda520c3f10ac6169a09ec13d1482054455d413d829e05545234139827a003c09c45f5960a2a5c1498a528bdf17bc5238abb028a29b22f7c5ef1482053451d45ef82a6051c53345b98bea151c2f745b58b7215142da4cb18e1a1a4637b8690995f15e42d04cad8ae2070222dc45b09f532ae2ea85ec99531754653c56d0bd9068e188830b0a32068a652c0b50025328e1b6837103a932861b582d2993f150c2a285ca8ddf1aa43774c9d8af6014c2d086458c8a1b9a64dc0c5020d326604580c0992f146c27d4c8f81160282306c6110c751826304854b0c1903ae0758c8e992b16640ea4c3b86ca30ea0d0c5230341324e18783170e3b09c41c847198e3a1a9e18486b50d4d1bfe16087190d371bfc34d4c918b2218a43034c8f8a022e52646c237047e084404f4bf986e22fe2645c6070c0a0b4424e418b82ee062a644c3650b95321e045809e8e0705f40bb809e8df31c0c37c4c858422004a632c04718c9320e15c81ca99030d941c54c7f8caa191632286bd076131f62c383b098f7014c1d94c798cfa1bee37886fa98ef09dc1944c7586220c8c11a4c738b2a153a638c1cb18df2ec432a4c6d819a12142214c6b80de19ee33d8c698e06195a633cbb10dcd31961d88c6380de318635e87010ca9317e4a9828b112d317638586d18dfe1b4262dc3f718b300bc1d34c578a9e184c2ec84fa8e0f0d441bd464d8e0e193436f852c98ab0cc41be4c538cf2314638086bc989f015c042461986721862626c5890b4d312e1458557004606ba624c55507a6168234ec2e70d061c0434e4c47841e024406040a78a4a0dd431840a381460024053412586da0492622c6110a3a180c3174c4382ea0d64087819498470d446114c41867a187261fc52f06fe1ac637086e30d6130f60bc81a0872b145c1ca4c3b841e09b412d43958c2218d4085c3690c610416082800b02150e4e1ca830b072530e601c83a2986f10fc20e849c986b023c0504c338a5e189c618c7130db92f5e1368bd6985f0dcc3194c2d8ac60e82233c5570359116622c846709f530ae164860a981f00046074c2984fe0ca2613c27705a9309601c810698470ccc1bf469f98261a7a610c7010dcd307e062813a8c67184431946a18de21a8260ec5690741305e60b85a09837104c20c849309f53066439887109f5305e60986e8982b15c401d83a48d731b6c35c4c138e0619ea608c48d07c60f0a340c0c70651192e0628037054e041a126c64b0d01024e0be8092849709341258328981f15542d08be707351b5637886d4980306d40094677883a106c12d46538cee14bc32986e48ce330043384c0d8b76096a605c61103aa16542cc86329813032c09a4c07818a04d2336c4ff0cd93016107826b04b5300e1a5818898031c5436e4bff81fa03ac00940f781ce03dc0094bfd883a24ca5fdc20f04b50626280818897db2fb42974bf98a4605e405f81a297ef184429085c90c612fd62cd81d497d705dc5f546638de2198a5f9c5d50bd52fc638186b697df19a436f4bed97461b7a5f5c34503152fa635c86db0cfd2f9e35b87030dd12f962d485b297ab09bc5ea46958d2a1bfc3854be3841e095a5f0c58b0b4d2f7e2b085ed0a96169a5eec5430c0d1bd6328870e8c9f164430345cf97b61c342e7864f0de92f6e19d861c97b31c4c3824bd786860e2a5eac2ff07152f4e17d8b9a97a30c7412f4bcf841e08ea5e6c0a904bd2f2e095816897932efc1be4bc78d5a19a63848668978b2efc1bd4bc383660d1c11a4bc184ee083c1a3832882ff05cc0bf4bbf97461ab25dec34901e22e525ddc18b030e0d240834bb985ee05ba5dbc0f902e104960bc812503412ed62b683a6976719e45d8c7010d051ace32986b2975f0dcc1b28638975b03140094bab82f2068a5d4c43708e12e9e0dc8204974b173c30e86f317471c243834ba18d562e7e38a86708ceb1c6c37186748e271c543894b9d85f22e6e1a0838a97330dfc38987150d5519b61a5818a8ca319443364b9781321d6a0c4c17701e606225cac17703112e4e0b9833102fd2e460ba850b06a606525c7c08302e1) (ReplayFast.packedGroup 6 0x277402789ba94ff010c022804714fd318602283cf0b0e01c463083b29b3b15746ce4d6187da35826f2c04100d92fa60138da717d233725d6c05d1759378e2c381c898d731ac6ce4de1818e0a0222fc05f08bd377e00d8c6b1b89377628f8c3c9bb7055403946b7803a055435b8cdc9ae311346b84ce988ee0ad46744dd98ae20fbc1504dd78af616826eac57b1891374e333868f0445374614581a89b9f0fbc2184db78ae236da34cc55d0d31373628f8baa9b97175c1404dc9806a0e8a6b7c3dd1add371e00c814f0e1137162ab8d9c9b8715c401d83a89b83005c6324dbf803a01c26dec0171b7701040374db9891a0f746454db780760e9a243c4130903121c24084fa8cc7198c0d74cf18cb633c26dac2491ab536ce1ed82a09b63118c61c4daf88ba115420b842109f536b62b183f105412ed601c8bb48853156c6ce43df8ac60f7a213c427085133862c08ce09b57160436b4da7851a369a6d4c5610b4d36862c080171b41369e2ad81ae9b4b09dc16b469f8d3e0b9a331c66301c11d2622487489b4716040e44da1849201bc63781c89b3f022412480ac87bf0f7c1d24c4f82ba313a6cbc04b1b2d3676010821f0359366e012828b035d366623b83b49a1f013c6874d978112349266ac027079233540d74d8d9b1a1ba26cac4df093d364e09080d099ab304c3748cae992f10dc64b46bb804e157466a828b049b1aec12681ae9b23014c2c38ce09b1f35e433c42eb8516312c34f82ea8e9315740d68be907351c963c2872502221d2260bcc4b0aae305a6c6cc13035d198e331867c9a8b15ec6ba4699804e0e6c0d784451a890c261848699058133ee2c38053048a33ea6c5c78f0f223626254878a88bf094c2ca81d488af117c22b4d2980a234a268ac2f5071502c60268c83048e3452057c2770551000e0588003015d361e23583a89b0b15242d845ad8b5a023410c4d8386ce0e426c0c46d020d35fe1b783289a6f013c69b4d7d89fa11ba6bdc6e71af3314463e4ce58af20ec42aa8ce49aef14945d54d758aaa168266bc5a919ad35ce2aa8d489ae315641cd4ce9839633a41d94d6f88c60e9a323c647015935b60178d6b8ac60e92692c2431a4935a61a28b949acf0db40ce4d65856e11d26b1c27901a1191e3308646952314640cf4a6595222a4c23d8a64976b11ac5da4d6180b62eea6afc8ff120213ea6aec523033d349e0258d269ab715ec0e44d598b260f0a6aac04d1aa933ee67d8c7c9aaf15a41d24d5598fa161c1218cfa9a7b14645d54d3589fe061a692c0ad0d0e072268dc52306ea2eaa002c663000933fe09b813b06da332e2918baa9917166c1e14bbb8b1a0f0a251c59109451c562cc8c8a8dfb017437e470987a2332a380c17717751bde2bf8d348d3b011434e46e3867a088a370c3cd1a491b6e0208d268db3011467f46d7808a33f2366c0531a3506460ba8190832f05d40cb418182e606020c1c173030506660ba8198832b05d40ca419382ea064a35ac3d31a7919be35a866e8c931b8c32446cb8dc61b82354c6e30d991976354865c8d8b1b6c36246c98dee1b2a184c70906111a9638486c889bb1c5426e46978e2a1a5a321c7010c85137636b84dc8c931b6426e43098d4a0c22002c6490009191e32380048c87190c0024cdf8ace337a689c1771a25320e0268c82998701946614d0180a63402167c3cf059d31f60298c7c97af0d945eb410b8c22042a608c065182119b60bb866c81a305ec06845df8c26177a316c6110c5918be308862e8c631844318418582ee06120c3c177030d06360bb818c8b5f18542d7419f82f2067a0d2c179034906760bc819c9aa70cfc30d4d1f8a42347a68ec5971a3931161b78c44814f18440534bf580ce2fd26a8c57919ca0eb26a7c4370935353608e80129a830f4c6a04d4b8a02041a6a4c57b18ce072a11fc40909f508e611c830f047d34f60128d3c98430fac2458cc68d0715e43418c21195d351e2b482a097830dac5e04d458506041a346c6a90d191af6270849a8d071a0c35e81cb07660ad423b813a9a2f138468b4d318b2234c22e0c5790b81350e2bc86449a8300946248be71a79319e63385a09a7f13c425246cf8e121b3a69ec55519a91bbe02285a10dde34aa1bccbc706f1116e234845a9a7709240e44d398aa6168269bc57b1a1d34d6641824919f534ce2bc8c7e9a6318a43024d2f80c60b4464a4d2d8af20ec2695c01902a201c205bc0b7002534a623d83b29a4f15ec67e408f811e13ea692c553195d348e2d584fa9a4316a42d846ef8dde197268fc5c9185d1ade35b80709a1331bc0364497892e34221f4c06507d1115e22b84fa885310a427d4d1d80ca12641e14cb9809e32e2619c509186533fe0a7828f0d3b0ae434e80748cbf1c0432f46f184921f4a351c56308c633fa333c7150d460c2232cc6670de21962683c58d1a0d346e15b8d009a33058467bc02b01091b4e35e87010da612ea23ac05319ee3402239c47309c211d2686c0531a19345e26f849a99ef33dc3464d15815a19843604d138a02061a688c51b01921272332c7010cc9343e15b81ca854300d41d2429985420a641944d0d99ea33a403a4cf9808e33e40384d0b8bb6181a660c4770c1106860d08c9887d316341f48cc099d333a43624d078ac6341a684c49109f508b611686bc990715fc1d842cf808e)) (q (ReplayFast.packedGroup 6 0x2ac3ac890e81573a94058805f0cbe237c055896f105e20cc00b883b0b9a2112419c57b1d4a00fc03786551762356c419824518ca24ca419c57b18ca25e2417cea5007e24ec420891f132a005c684465f884602c20e9c01718d102c60558ea5007e074c05889731266218c41f8089105e36f432a865f015a091c4bc8c1111bd20be1e283d7182a2562058cea5007e02c41e885791b8215e41e8882f18fe20ca36bc5870dad02c646f893b10d62104752800710be02c44ca8c1103a702ac752803f11be20d4438806f0cae304c0e9897312663abc23388fe83a720d446f80ab10e239c4752806b0406074c031803f106a237c055887100de19546288657182624ec482884110d622d46ce8c6b016233344b0855b132a266c66b899890e331d475280071d6e217c4b983d712b23a6474e485f87a20f3c1e589831d1e2582429c85319062422055c06b1d4a019c055820290b30f6c6ab46db92760f5c49740ab9d4a01840338065007e01ac103841b02c602ac4a0892f121e216449d883b07ae3682055c0ab0db621c42e6886a8db720cc32a8bb10eb21b6c6d589948eb3247c2e6892482c70f6c60a40ab878a305441e885f01560f5c4ae89151156058c36d88870d16196c73e40ab90be20f442088b5123e1d644b0808907aa02aa42fc86b07ae217a055c0ab130619540b18e7d111d20ce6de883297db2fb430e4ecb878a305241bc837121d3b261c486388fe711f43f94ec780ca126a762c12b02d5198e2ad82930cc53b0e1218149056e379463781c49d8315b474b4ebf86460c440bb817d013e028c01982369d7b0f2c1d8464382f605f403380128157197c5d881c5015604543214ebb8a22065a75ccba106f925be752800711b60f5c1ec83d112b23a3c4b74eb792760f44499495d87ae0f644ae48b1972e1cf2070c4b1022222c2002c00501c13ad61c58ea69d633ad475883c907a625ba75ac95912c20f344ae4eb19d6225ca692c04b1a493ace2b4802f07e60e9273dce7b119d3ac61e389829d5f13e427784e709ea20fc10f8d5e8eb321ac121891e8e731ce404c87589d5b0c8c18c817d02f2030421582569cff39fc6e84eab8abe3132684c06f18de338242ac0451a1233820b1c17b02ee00dc1518163020520de41b8925123202c442a4ea586220c8c7528235036a3a1a41ec017003a20f2754c8cf0796234a753cea704ce09943ab4ea78ea209a43b04ea58b6a237a751c5490b4d3a8675083cf07962572750c95907aa25ba41ac01b002e20d272cc0371cb13a7e23b8e929d2b08d4608c56b1a41207621182549033106c40c83d707a23a5240cc81d079220624b2c5cd12c922e6438889311721b6c0618143124a046c15a81d4931317344c448678082010c4338c1110993a762e689789d3717344634e998ad22f9274bc3ef08c20e82058c08901613a5620d89589d27011c1d94e918aee1682747c5691d1b0fbc1d24e8b808e3a260aa80709d0f05ec0be80129d0b15242db4e838abe0fec2d34e8182f60c6418f8179026e04fc0af82d49cff19ec0364e7d8086050c0364e7b91a60f2446d4e798b12290247bc03908e230b244ec17b02f205040a7814311ee227416281349cef39dc1238243124939de27c84ef09ce13d442a8245183139d60be8179018139ce1a9837c9ce315e46324e6f88f21b4c67a4e6d81320602259c4b30f0d1abe2b4856708d91a6e34d86ae9cd704b409780129cb30a9c72c4215842a096a734c36d0a3e04c461e45f18a96150c2f84e678a3e049c0cf4e658a3e049c61e4e63832e3986338852c9cbf13047254e5d8e262e7c1b08627032e16ec054842c9a7f146c69f842c9cb7120c27d4e51865e098c7284e598ade070272bc51b077e10b212ec5c904b3097418b82589cab03cc6894e3b869238ea729c64d1881394610682229c9f073416c46498c921872720c6031c8139363f282df0fdd392e079846e9c9313fc5de4e4786d218d43854e45887e03425eac36517a91c2e1a082fb071d1146228870a9c8716f43134e4182560b5a313c3610a22189a71fc5170a7938f620480929c7703c40c24e0d81a638326f8c33b1be2178c3378e398e22187a6e9c20d1ba538de06485d9088538d61628063180d30362ed8de08d1f02a460646678cce1a3c1104def89fa37ba349c6930ca2060a719c20d04ca088a368c5e30529114636884509c630d543124d1586c63452717c3390bc6186a716c2f3071538ae2de8ba49c5306cc1544e278b1e169a712c5bd0c4d388e2b483a68c9319243874e2186f6387e5df861c9c3b13fc3368b950062026c07180129c3709d414ac339052a186a70cc56d0749385e27f8b949c2b10ec0684e1385fe01dc0b74e11867e18726fbc34304da37da707c437093938362f082ac9c17144c262853c9c1313141df81290941381e2a38de69c0b145429e4e038a320492700c3610c4a19d40cb469581ae05fa14ac695052937fe1c58dfd862e08da6fdc09503050e461b48635072137e607f8b949bef0d941c84df589fe35a26f9c5f90c4937be2898dee9be30cd404c80df030537be25e853c8d531aa43874ded846a084c2d84deb8072355a6f4c5670bda379e2a685b097370d8c1768b9a97d704342fb82d694ff073412a49dd89fe2faa4ddc4ff03150bd61b182f5071d26e653f89bb00a601444dc49bb94fe) (q (ReplayFast.packedGroup 6 0x9e400946018c0225e22ecc611185e13ec2cb85d90922182a638cb95031600c40504c5383162e540188c8e986306cc1014bfb86e62fea60cc27b0651064608b81909823151c2a1860a847b08f41584995868e26525fec063181529fe01a83a89337004409d49998a4218b210cc273156902460488218932b08dc14b8328931314941ba8632930703fc0c649798bfa153a435c50110d525ce1a78bc892df133472549658d223942452c3491149258608b850f032908f618e823c92bb0d245ca478587921e124acc0451d8525060228e8892770f3c74549378aba3352499c3d31ae524be1e48ce4924b0114638491f8ada0e8248cc35f1c4924562a98e908cbf156c32f490f808e3af2484c36f1c81241621b8e5e91ff14447004695866e1a5247dc0231ba123d60228db491a7012c67e4145828a33ba463c33b1cd9218e2888862909b0d6c42648bf867e060245cc0531bc522d61ea8d02804b00946b848ab82b238d2452c5011bf1228601c8d6e913b01946dc489386ce34f230ccbc50c310a7e1a28188818f0a7c06347038ada1c0a447c3f91ad9221e0338c8a910300ec656487186c22e7c389887090f30d9c73248718a22218c0ca85f7021a127a435cb950316022c5ff40fd81fa0632433c5110e0a1c445cf87130d66065c31382471845218e1b0862490bf0cfc3348ba302fe38346a94853839a3282426c50d1be521162888b9f0e26065415d86249083165c24883c2907f0d2c70e483d8c822fda41dc641014d20de283852c906b04c46b3483386920622002c089003e0012417c52d1862189240cc36b14fd1ac6358852e9027017c64a480b8072116c7114785803a155438485790aaa32bc00e86e90dce2fc4628839b095a3a4a3accca318791c9600d85570e11031e0638dca8e4301146ad469997e2304c34c47038072361a37bc051029a39ba1f6c3ed1ad91b6e013855d07351ad602b80c502ae04ea245c48b0c11199629d863681c3019468e80e08cbf0a4c0d743e58ad23a5a191c1eb055903862468e8081630adc6a440a580ba04fa035c06b1016197c332807b0162237c27784f507ca3a9402d8057093a02940708933114a24dc35a847b0f09038605883e51d4a0c6402c832300aa095407080a500b613bc27a8057093a237c0bc86b50db601dc39246db9142090c42646b59d663ac2070c05b09de13d402b849d02f21d8c3b2874300ee038439040a587ca3a9446f8eab00b602921f2c65f0e0509362ae8027049902c61f280b100b6197c332c7031d49046e0428165040102c6035880b0cbe046c05888df06460c6475987031d4a016402a82550d6a199446346b580aa2142332c0591cf6230c12187628cbf001c0148ea489f3014c37b424d9ae20a4c126411b80d60ff440540b180d602c4200880a8163237c2af8e2711be3aac03583230632095c058811b07ca015473b84f90cbe0c8c188875103ea08d232fc3110632086c0fe8eb489f3197c08d43e580d6202a0d6c0270aba06b208dc6db11bd02c627c84ef10261ad4052c4f909de0154216406b91be1994052811b00d61d2475440a591be01ac2af80a50b1a02c2052c8d30cca01ac46f83e5003600740bb817d0e9220f405288fa87cb199438188df00d60f94023806f0caa31445d888c700d61d6440c8c650a7e15fc4228c6b03ba214a40cc3ab106e39dc6f14759808e01bc32a8bb11d4a017c4718ce111851d261f88d568ccb1994463471f84b6053c664867e8ccb05dc0038ea5006a00c408d88df00d6199438f87590146086c019801511ae21e445f8749119d1d6646f806b0cca163c741471f8b1e001c75280351d063a82332c6650236237c03583e5000e3a9401a891512320f2c00a89250afe3192332c11b000e3a9401a806b11be070c022871f1d420f943328e770eb219545d88ce10392161c4bc4759802a01ba38fc1c30236237c03580070db713e42778e830b121ad6216866586460c6412b8e7487cb157c690411b80d6163408d88de84b715746cd425384a61c8c06c873284a7037c06d871e8383163408dc55f01630f942d340ab8cf2199408d406b80d6237c05580b1078a351c36d88db07ae20644b240b191b602ac03588df0162094c00a801d0036006432186b50381094e058841b015602c4129825b0c8600d44b2892e84b702ac05882530cbe237c35a89151d5a011412d806e8d6b15a46d9425b925e39dc12d465f800e1c0a129c253015601ac38180330405096e32a8bb11ab61d62129c0ab0162190c01882531102173420d889284a702c40558555105e195c32a8bf118262ec4332839b0d6a106c033864300661554129803100d60c8c0bb83190cbe096c5fa820905ee0b1441988f5126e06bc1f180df0f2920ce2cd886700ce17344c488b907c611dc645465f875602a432f85cd17f920be2cd806f00e601040a8886708563a6c32fc4f909de139c27a841d1831094e44e80db035d070647d88870ad608cc0e082a3040d02c605580b104a6005438142538e06197c01980070436094c6098467117d094e12986bf1a5a234a129c17d02f2011c02280411232218c12980c08cbf05dc05140b18156197c49980470e0600542bc8177006623d4051821b0161197e0bb8e9d008e15e42e6870301460054019821b121202c62338c530761029611980a481573a94058805f0cbe) (ReplayFast.packedGroup 6 0x13f425e8ba88d5f1abc2d886151a453d0e1348eac9e830ccc1348e1f1d593cfe134837a9e7b0b7c1bd4719841a1c6448c44519c5e178c2284f3b86c2066279cc35f105d25be280896e9277006c49d419186b206426b3c2fd1acd335e0738cd68cbf008c32f468380a61a0a324c3330c9139762888e5c83030cc40c0486786a2219a79bc2ab176a0aa25aec66916b90b5e18582d69d2f165c30741819d2e06026c9c0e51b251f0e284850b0a0e1f0a79ac5090a161d3a799c6f5188131561a98c549e633c6c3a647658eca1d0a755c51b093913a62748eaa93fb01941e146718ce214ba4fac59b0a9d16be36f852e842f085c2d7423d847a0e8a4f6cb5513da27d44fe4f2f8a860f0a788c33b02fd1c6e788871a9e5b0c545d54f2b862a0c2c1554ccd868e08dc666823a99030d546194b6d868232024c1c349130512e625c878696bb0cc40c04b5596aa2d741e58b6c93eb0f244fa4b5587a20f5c5aa4eb59d6a323a794c047125d364e21f8d928cb3196408c4783982a0e8461c856d055d12ce25984b90f053c9e2b183a69e4b1d743b482630f0108f601d823c905f14244174f23869225e465082ac8eb316646978758897312e43944f2184ee0dbc1694d9384f2364a742c5431d0939862858e6103253c7e1a9837e8ecb1d7c4b087649e3b002400380c09d7f14844c483751a3a30f253fc56914fd09fe1b785fd04fd3a9675f8ea48ce319c40ca4f1b8a1639840ca4d7f8c2209dc6bf40b1809e02c278cc0f501ca329211ec347006a00e411e4f178786152c2214f15824e131c24e4f13886e325c209849c99ab0bf466a4f118d9614ba787c4b30f153c362938d8a9e17152c2a185ea8f7f1e5c25a87be9e131f0425487be9e0f142c1a98f029e0b1e8425a87f89e07194c0cb4e638a160d4c7314eab89e210b22eac2ad0baa328e7558ca2933700344cd466b813219aa780c9191dff2f6430e4efd8ade17b2482c50112091c7e00e871e9df714040c54ef985e60be414040a58022029209ac01102693bde2af82009b7306d46dc4ef5813a03bc0c242cd86022b12065c2cd01950046008800f0181042e290841b0215032e0658ef38bb60a026f1c2ff1bc52efe19982df1c5e2efc383435b822e0d6a353c12900aa05ba07ec5010696027407e468f86d61a3a10ec335043a0a3414286a69de308bc1394eef86661872745cca51d16004a776c59718ad0b0613a82e1058101662a1856b00b13b4e28d8ed29a070dac0e683610a22214c68182d48d370d8c179838e857f09d41a78ed70d360afa2ebc5d70bd93bae290854f0c0217143194ee98bba10fc140460b86c2182a13fc27f05a93b9e13581cd06d62f8a772c3e701093b8e008800b013d0a562f180db0529188e2dd86229dc318dc6fb4e2d86c638b276fc3390c393b6676c86f51c5d3b76211819c9db7180c68f4d8786de361a736c36305e60e3271cc3d70b4138ce2c6854e97d7148c1858baa8cd738cc3358e6c8dff206418e885286b70d6c2fc86ff10991a9e3538e388d1f2e7c3898beb063a1a3a66dc12b0a36336a76cc33701be05fa76bc34f06f93b5619f8ba30c391a3e1b0868e92c30d644b045d98ac217b2191c5c90bb10ac619182b09da710b41db84309da30cbc1114ecf8b5610b2766c2ad006e0aaa761c00d000e02826adc1b91ab53aee2888361032921161b088449b6b0d8475d46a988221aa46204ba1980e2e52305c37d174236d22a6c5650ac20aba2a4c54d0a92182a75ec5990c153ade28e86328b6715ac2d94e3d814638f22ecc5d9085930663098c189d6b00c401982ae9d6317545ee85ea9d5f10fc27d4ead865e0dfa5f5c51106c22e7c3898bea9d570aa42b782ac9d5317dc2524ea380ca04ea30fc33d04460826658861e80b30804104805903a9359e07a8d66826b017409a4ea18b2e181a74ec52302493a6e2cc86069c8316247204e97978e0df2749cc99000e321a745c1231ab93a2619880d902fd16562ca85ca9d070c541c74d038bee043468144eb89d6026c0494e81994a357273ec33f02fd39ee17c82710c6e0e4a73bc27705a539d661e805d175539c61a380fb013a0612737c7131099397e308863698bb317430b4e5189be138c2164e4b80ae04d2720c58b0c6538d601480849c4f162c30346758a1e0d8442681170ce938962918c3d1ade2eaa70ec347037a03ec1544e0d969e2a340a48a009c0300a411a4df986d20e3a6f9c2711739378e13883929ba30f142d04dcb8abe3a8c2d84dc18a1a24626dcc09d04690b0608782c0930714044c14db58a22310a6d5c34f05c60df26d0cc790bc931fe292837518fd366e13c80c50551186e199861a9b0f180c3194d778c1a23c26b9c63f158935c607c82ae9adf04746524d6d814e14941ba84231755359e0dc82ae9ab703d41544d5380aa01740b44d4d82520eec2504d0987321042681c8630ceb19d40ca4beb90c62fac0ca468f8c4e1a3c75d4cfd8dea22fa05fc5c9017d33be30a8213065133960918d4c99af047470a4ca58176329266ac1b3040132ce2608437196502de05e80b6980b0cfc66a817e817302e46024cd58dea354a335c6910cd533360de8c86999332640038c8e995b14940924ca38bd60ab2650c0e901f6004a645cbc706fd31fe605805f1aed31d618e830f055530160598012817f0dcc05f8c0492f3)))) (q (q (ReplayFast.packedGroup 6 0x36fa15ec98507a2208203ac32106360b4c000832509da13cc10383b3114215cc2c4858d04ae129403a89551256251445e89a5056e207203ac9b906360c8416982bd00ea0aee192831b04ae24d448d884f12f501d6192831b04ae184403a88a3124e0aec23f87d30b7a1fd203ac07505721a2c3628f5d11761f4c12288a6857b0c9418d825706420b4c4968913115225244a882bd08fe1f42416c96d079620b2450c001040e220e2b287f38c2a184c2a747cf86260c6c308838b0c711bf61f0882112e20f2c4af43e187c2206c1e7895a87c30f1c1ea881e8767184c3088e268003184c18d86110642076c0f681f100020ecc3e782d30dfa3a841f0832106360b4c276861109e6127430443e1878a30843f98d751b6e30843f9846319a216444b5832106360b4c308860908ee2ea41f08911125a220c65c88a687c3184431b83e08fe70c8418d82d30fe60f244568917128e0adc4988917064a184c18d86110c9e095c40e89668fe70c8418d82d30fe624d242ec4650bd51fce30985cd130232444bd46fd8f9e0ecc00083c503e207b40ed83130636184442e86fd0fe622844c0853b071618f2450c3c911a11fce016857107491bf627684f3094a0c8418d82d30d9a1bf44b88949123622bc4bf82b70fe51f4612287d090e715c4450486d8b9a239242ec41b03da07c41d98313063621723e7c001078a00b462780010f9e0ecc0f6886d10ee0f4c20d887290ef24e42e6841b131521ce7b5893090db07b418d87cf1aea164c0f883b3062621761c588c910b7184431c83e0909f0ae440ec2450fa51f3e00083b30f9e199633288d48f9f0f140168c4e8dfb0f347b246cd8d9a0f241e6895e8d9b25c41e9895a8ccb0f3446c43e79d6626821f0c5cd134d0ece0fa88dc800307d400083e1076625d21f0c00103ea3db40ed8d7912410ece00081f51eda2ec40f8894d03b624840f6893d076622dc3098611083a21b4121804b11a6071403a8573056a216c4ce43b3809e1b3415b8ce112ea071440e899680033db46288bb103e207b40ed831b06421bf400082d307ce15ec69383b307c2013c6878ce110ba25444a58d29085625221f0c61309da184427988a9109e0f8445e841d115e1274029860f19c2164445d43e191660ae468686648767349c2bd83b31152213c1f088bd05723404332c1c7115e091421588ba87c3308463e88ae876715ec6878ccf12aa308463e89488003076c0f681f11eda1bf433286e917e200042b9857b07c225aa000c1db03da07c47b686fd1762184c308800107ce349c0e582b50f9e0ecc2cb885b8932183a1d9cc51176233840e582b50c2618441d9860f0b2231f44bd43b388ee0ecc46a47cf9eda2ec467081f10f9e21744a8842b1af225223e7cf6d17623384628807510ee26942158c7d12fd0f9e0ed88c487c30c8418d81db03e23dd416a802d0c2a184c27284f31aea153c48b856f037624a4012887f0d6a055c062848d1b0100060ed81ed03e23db437e86650dd22fc45d8861509ee184c19384ed09ca184400083e107ce165c61084991dda35d4307856f056a1f3c48e891719ba24a23e7cd27038e09143e7886910c2337443a47cf884623921f3c1db07cd0f860ed83e107cf235402988c487c3076c0f883e1118a233415c88ec87c30c8418d81db03e20b540f68f6d0dfa2ec419283e104aa0f9c3e78d27048a106c43947cf90ae091c1f5c41b124d0f9e1f387ce87c3076c7b68bb107c2071c46243e183b623140ed81ed03e23db437e824506420c6c16a83eb09e6216c1f08cb508561ad44c589671a82225242dc1db03e20c8418d82d50fdd1bf65d8831b06422444496857b1a6e229c7b986e917e23ddc16a8945057201d4680804b126a216c60783eb87d612340ae86fc981f24e4607893107c21fba607c001005a35046078cdd110611144a182a702ae326a7bbcbb1125a34dc4538c5118fa24d47bac3e71a393db60f681db03ea1b9c7b6893d12223dce2bd85a10aaa24fc75989309edb1b9c0f881ed03b607d433288dc9aeb185430985710a9d2076121842b10d9199601686150c26199440e85710a9e164c2e68859133d207630a8613103a153c2b985931aea3dae2e689669bab17344cf481d8ad615bc40e857b1245207669c89a08ccb0c9418d8f6b1eda207433289491226108c6aa885c92d715e42bd891a8ccb185430886650b22172a332c6111ee63dd44b58dd5131e19944d54f758572375c2aa847512b53dce48d8f5f122d3db601686150c2615c42a785911eda3acc4914f6d9eda3d9c7b78d0d1ee33acc4bb4f6f9d662bea7b6cf6507ee0e927b5cf6b0b9a25ea7b5c5cd133e3d7c7b4ceb312cd3d9e759894e9ecb3acc4c34f638aaa154c4b444818a6e12027b0c56d17513d7e2aa83c9195d156622385590bc90a7614e8de09ebb014423f83b49eb7221c2098c96986716f46194f5986a6142c61f4f57867a2fb27aac50b17d93d4e28c836718793d3e011855b03612d865b08f4f13f53d4618f831905a515062a085e494033d44500815313653d460aa814f14b93d3e5ad83d516e92d867a78a0107962d827a7c3c7079e27ca7a6c05501093d2e00b806e9e93006c0374f47808a01ba63dc58718f531e663c81ae9917009c0d84b9399162e4a38dc71b1c613d162898e0e9a470d04795838e8c330cb413486189753) (q (ReplayFast.packedGroup 6 0x75c1148047125e0a944b482ad028205540a7814912be222445684650c950ab61e88579008e0ec4363865d00e50a961e88579008e19120afc6130c22057a114c7cf12ad057e2cc860482b7350c3704017918a0004156857b02b6005c0f58815054a1b9c5d88d27100a08a415a8c5102be208415d881f064e0f141e98c1510350c9e30a8613103a0ad4193882b102a0c9418d859304ae209c1f5824507721f52193c6130c223a8215dc61100a60f3467a8c7b198220aa0afc2ad0002056c00b857b03d6205415286e71762349c402822918a21ba437c8bf1057620ac667880908d6207c0298d99103e01740af83271052174c2a982b5062613943088c1f100e2e5427c881b1d9631ec2fc87a70f6a035c06c85e489f30f24012446b891a10ac1f5c815064a0c6c3088257104e09143ed85f90fb108a60e38d01048a08a440f42bb85760ad41648cbb10110aee30986110916193c40f8d91104d0a960ad8001054a206c2b886150b622092152c001002e07ac0ad8815055a3d7c40f85cd0fe9056e156815b054a0f4402285c0854b056c5d886e70d0a2fc4156801703d60aec152832707d624c449c88b512850fae7b18dd707b20f5c2e688a6854b184c1f582a508d50fae2bd8dd118290aee156801703d60aec01d8e8f127e25dc1c6c41b1ba90aee00b832702b62ec437382ad0af607ac7b18e391262256c20d8f6a82b70114156801703d60aec1ec83d707a20e340ad81b905f20fac498895b19c213e21f5ce8f127e349c42d841b07d5056e2b7815b126115be670815b12b613e620d896682b7220401d83250626056a235c55302c625f21c6c93919c2229a15dc0170c260a9415682bb071a11ac022801703d60ab415d88c90dce3384693896710c210ac6bc895a88d70ab415d838d0dda196c00e8f46871b3d8c6eb43278c260a9215dc01703d623240228ce1055a349c6ba82bb0dce1bb432d8f4b064e164c1c683eb884621921c6c2ad008a350c15d43278ae2211c6d98d7912f50aee0228ce11aea15c401d82ad002e07cc0f580010c2a13dc309832709da139415d85911dda267c4bd8e8f131616dc3708c311dfa268a15dcd271aea15c430a838d0b260aec2d88afa871b35d40b1859c857724546ba86130b3a108c43a82a5854a3bf2156c01703e623720adcdd91d1e08ea03ac0451b3d005e00b88dd07d6233403a8001062613b418d832109e607bc2b2822b1106162c2d1858905aa0ab4235849b0f9e0e3415d815b0f4a1fbc17187f682b7184c18983210982056c651446b8f9e18443f787ff0ffa17e44d542bb9c9a1fda156c32106360b542b2822b08d636dc15682bb12fd0ab61e787cf00760c94189832113221a8c23087491b5a0ab411d888088d71f3c416898087d7005c4668001104607bc2b287f310222054192831b0642162c2c482d51056095c42788268563123c30242a78b0e014c30986110c0a33a4303422b8c2a184c71940178002167c1038017114508a62158826802f005c000859f040e08a4023892f045508a600b80010b3e081c114822b8b66258a114c55507ae08a45f886e90b42375c2ba83eb12d508a603a88cd04560a9c1eb85550452196c3768dd7056108a603a88cd04560a9c1eb846b045213e4494802510fd13e61eb85550c2618440228d490fa20ad40a788731116123c74b446b8aaa00741eb8d05088a01d4466822b054e00dc06282b1008a24446a487d1056a050408381bb11aa185427b832709da13947518eed091a263a158c6130c22246c45e892a854f0f5c2aa831b064217dc2bb82d50b421ba43738bf11762161448d892900ca22d4012891d10fe1234062815b027508ae1eb85550c2a184c2b7822b0aee168437486e717e22ec46828585088a17cc0d985b7124508ae2b783d70aaa185427b8613064e13b4272822b0a9e3bb42b985a10dd21bb45f8865b1a0a08a422282a70be508ae1eb85550c26246c6eb86e917e2341422285ea845324ac44c8045029e1f4200bc8cd0002167c10386d910860ac4235807509f203141158229002e154c2d989a0802f005c1e88dd70e121bb40a081550cb61a0c6de805d10d111ae27c846b116d08a6000859f040e20c46ba8553109226841148e8490632334000859f040e1b6442182b109f208ac1e88c9c84570f446ba891d0456005c41c82291102396449486e10dce3144167892b0b22249c6418eb510ad08ae48e815512461c2411585531cb224a227cc4f90b66248a27cc87307a235d401d88a9003220c444682291a1a323c44c884b0b2213e444a48b78ae2184c2f5487382aa053c44642b18db2210c1e880470ae2184c1588873116e24a2439cd750ae619163228d388563210c36c85710002167c1038613116e35d42b98313064222841588881045621ca454c3d119f120c600b8019106121ce1e888731341228623183ef1b6d21ce6bd8d38908700042cf88a3040d1b66000859f040e228446680010b3e081c2d989770ae2185427b832709da13947768afb0ae20e5c45485851b660f6c34588431b6e196c00b8911130e21cc23088910db22682488c3d9128122f624c85970c0922de23085ea915f005c036407580ea16cc47048a9922e058c48d45b38c2a16ca453c97112be262c2c98d7491470004450c615104a16ce11585b2903b153c2b588248feb106c41347d187ae) (ReplayFast.packedGroup 6 0x23cc48183b1113e053415b8cec87630004485890306420c4c15584e509e624b4238887d08961f9a158c2a70642184427288f1056224b4147800106260aac13086390fd209bc1388b950f9a1f143d885bd0b9d0ac615380a5119a0ac430288c50162226a158c8d907a60ac4173cf67128d0ac6462889b0af6053415b8d0f0d121a84173860b051a0f9a052c8dd0bda07ec052422b92960a344c6410187622332052c8dd0bda0a9c05281011042205c000861306260c6c19081e3045620a42ec8da90552162c2c68bb505aa0f842c9422b9022000440788170c2a184c189831b0642178414682ab045620ac2c587d50fca153c2b186fc845717dc15c82d50fbd0406000880f102e0c4c190885d03c60aac414881105620a341d989351055029646e82a7014a217447385cb00020c84189885d05562334076c28d0ee1029646e85ed054e078c00080ed120608ac0528101121508ae00083d5079e23f4332890082030004479804511f213dc27684e509e61adc47e85630456357c68684f9121903b646e85ed054e078c00d860d014a03b43ea85850d3a263c4aa810112551a7600d80ed0faa1614190831b05aa000418982ab0d3a252c48e828d05721f7234ec8cd02aa1bdc146869c8b0b254c4c689291352250463785848fab0c6c1908d1d05a60eca37bc92917d2245c332c563045503b646c88cd003603b44be891b0203369c33d894081db006c023893b0cae19546098c511b4e33d449484f91351029646e85ed03c623c4153800109ee184c18984ed0636184419084f30ac217646d485eb0c723134154858b0b1a11140768101114e09bc24d842d194a029446a88cd11b223b437b889a8c1b183446c83cf11a9183646e8d0711b20f54468460b928e0a344b445ed91e20a9c3e7457385c6182a1d8c28d11cd0a3e00083b111f2242c147887c8763317c146829311090aee5da856d055217b2153c2a705750bbe0228f48854f0a9c2b9841b10d90b3e2e6898b133e0f4c7b442a7854e199400b88f0854f15cc16782a711aa23142fb88f10c26184402987ff076217e46a487ef0aa2181417785ec876313b427987fd002e126a153c8ed118a235415385cd0b222392167c1e5101a23c42b9826107621f5416743b187620c94276831b09e6221c33b8bf5058a0bcc24f853b0c190b3e47883b1002e000446088ed11aa23642ab82cf19c63a423eac3d907a2005c4b84573919215cc47842bb85762372302c0010aae154c48545cb80022302164c4450b710aee0f388f10c2a0c9418d8611057616341648017083a290431c85a7071207f42af88c9104a172c4b183d5130d172e18d832504be231447282450fa90b262c6842b0b9618e41378254857723c400b88f10592235430886150c0a184c31c82f90bb20aec27284f30ac623dc1d246058abe16c2164c4ed09e60ecc30282c9002e1272302c6130c22162c302493d8ada08a2158c6130636184419082d505a6162c158485d8002184c18983210ac221742ec493585721f7a496c02b124f015c0ab80849247150c3024921886e12f42364915847608dc0458c0092270ef469f4911863a0c3c15448c7801632f245ec0f11c5122de13082dd0d1d22d623f8ad6915b0cb4456482d973e1c4c5c8882d1c6122b6172837c8c8b0cc432248a986de18c244ac3631129229e1768c2686bf0d7c61948a386ca09b45f1489995462bfc1248a2e912b0bb46d2488d8a36129238cc35f0e31222e1a28d1490eb0c9443a4889886a036c228485d90ba0aa243fc9f310fe27ea441ceff0c4d22061a98f4290ff0f24501439186860e4243ac001046d21ce13488648cd70cec3354869868a0e2a432c3311eb121860548f0690bf14ac5f7869490b718dc57e4857888e291a427c2f90725212e1ba8e648823187438686c90821212619c8bc51c5d211e28f8f1490872f1c0bf4839866636aa418c27705da0d8c169482d821a208e2fb84a0903b1b7c5d18e2e89df13bc29e48158b3229b2404c3671b99201e17d8b6c900b13fc29e480189be2e5220fc41f09f51fde57183c915911fd610f8a228fe7160c7ae47ed96aa0f3c1ec83d516ad1f4628e84fa8f6b0f1c1e689ee8f4b0f4c4fb474995922b5c1e589c88ce3142c1ac86708e13359456146f99766369a2f2c5e51cf91bd679988c68db3099c61146b586821a0e13b82ed10bd192e29d8b6a8c8b0d541be45e58dea38422e0c5e101a630122dbccfd1c21071e15c8245038d15662ad802718f215622d9c0430036052403845a38a3214f22cec34510d516662cc8a6b08fa2b7a2ccc47b08f229da223c5991486111c527459988961124568459588de3864238439b804e0e6a2c9c4ed09e6126c408882b103e208415c84790fd915de19f8bc91c2115ce3088ec88adf33745f38c4889f3162c153446b856a11dc35a43eb8af2243a1dcc0470032053c03843b18c261844163c599058e181a1c6c6150c22093c2ca42bb89e6139423684ed0756126c4d08963130e0aec57d432798a2243a15dc44708f2200200bc53b1cbd000600b8000854b010c0a487d0802f005c114856b03ae24fc00b82290ad60e3415242ad8836267a000c00111a908a630a861313e90006000880d04520a9600b81dd11b908a600b81d70c2a184c114857118e6185415285cd0b62267a152c6150b6224fa114c01703b2))) (q (ReplayFast.packedGroup 6 0x5540a78aeb0d462942037c06f13a6046c56f81c115a60fb4384c42915e911ae2e68afe838307043848a2e838301bc4e981c1143600a4025811b15be106c57f858119c21a1460981ad043602840438d248383012c08d8adf08d63672037c06f15a6046c56f81c10d7110a62e683fe80df011408d8adf08522bd40378ce11a4e2bfc2158a2e80df1a145d88c1300de37141e287219436351c57d470982361aee20e8ade8d73107451741c184862bec35c81c115e91ae602283d70e422ec403741c18236070456f446b8cf22ec467083fe8853046c56f81cb883a28bc6d68a1b03960ffe20d8afe839716046cb411b80a6046c0e583ff13a60f2c1e78ad315d636b450d8e7915fe33843428afb18260f942148b0287ff072c1e2811b0b0e014c1ff8ad3004e07f4561846b0d0a304c0d68da715f6086c5818e851b5111ae67088d315fe108c51743ff911e046a15ec42315fd072e15e89d303963dbc56941cb82360af44e983ff07561c240e581fd15850af600d8c68834f2bec10d85b482372bd415e8af50b0e09840d381c3078a0f441e483cd13a62b4c575846b005e046c6e280550cf228bc5d888d288d72bd413081a70386286c15e83c507a20f241e689d315a62bac014811b09b63b0c6e485010696118c5ca406f8036195403742bd8aae32720e5c1cb14a2096c35d86790cfe2bac62886b918f61b6c23b844502ba13520e5c58700a60af434286bf039611ac63d470995be07f43848a768f9f107412c47cd94a20af4374468782a2052c52882c914ed01d612480750d0e22e23dac35311590afe19682be844f000411347b1879e1ed23c2c0451e950a9e25e82a68b0b147c2c2474989fa248238ac55d19151bf62b08caa8def0a4c7a746cd8a223cea35bc31310e90afe16f82be847b307411e46a186de3baa02cc55f00b10d660108c6a85830d64160469f85fa356a34ec437097e139234cc37306511a461b48c888d13230c428824911c519661988b928c9b285450983d3142d13be27384ee8b4718e42d14645896a14b2316c3331ea90c1e38687110d221acc768830706f508a611487488c2b106c250460d8516312c0a9869e8c170c2c16946058f6a27aa26dc00d000e027a227ceb90329103e20784db089d17ce08884af1e350e361b8838c8bdb15845f945cf86ca09bc5ce4541868a13fc4dd85411729172e2918593975639d44354585887e04b424f45678bfe17ec2a745419ea60b2444944f98666387c1bf44f78a1213b63268e2e89cb0edc75543e78a2e18d41b4862e87c317245fd43b38662210c32243b1973e2e421cdc51d0c590e3628c8d3d175a30f2174c355105d0b9e27f8e3e846317142df854e844f089c1188328859f01fc03c80128593022c0188bac85772eac185818a855b010445740059cfa001445f42a78a26353a0e3c57d038d0a962bd80450aae006c15281cb054e01c41708d8d1bad0a9e2ab8cf0854b15ec2ab8c66814b010c0a180c30cb20292115c5530a8234e2114c229138e0f1c4e2422987aa0f3c563404f88c6309200bc8f1002e013a080c02f0745013e02782a70002184c189832105760a9c156800106420c4c15587e502022302052c01b008601c2027c2ad009e02941538001054a240c4a5895f059208a411586570dd20b3c68e88b30b6620840f08876859f000448185571d22263a115c0011206009c2ab8c13035e0ecc11542c98002240c2ab861312e224dc657828304561ba45f8839b088a0ecc2f942a5855a013c05282a7054a172c46888cd0aae184c276861109e62fa416782c90f0a25f417380270aae184c5f88c13073606bc22282830be6159c4bb42c98aae207c4148937195e0a0c3748bf105920e6a167c2cf11a90b9e3748e910e2a25fa167c6bb17d2155c3098579126e32bc14186e90dce2fc4628839b1a52111416788970be6159c44842cf91360af6062815700561a62152c5cb009e08a415680a5054e17b40f082bd071a23442a882cf035a19fc609865b0dd231247488575104e26941528d1d11750b3e10d85b511c10af64a38027071a25442ba856f129e159c4a942b18a4e18da156c04f014a0ab4366841b05620f641e9881b03c20b3c49842b18d9a106c4af83d7104207841678938855b0a9c052804f055a0ac41148569130d0ac62cf89711eca0af2156c3d9079a0ab47b8881e855b08a42b482ad045215a41ec82b105d21784000832106260aac192831b104a241c0f0828d083a19dc49f886f048e1f32158c94b05620f4c17342e987620ba41f083cd07a60f9c27282291ee21b32272c56d0ace258a1f3c3e712d10f861d882e9131a3d9436682290767159c4c343b187b20f441eb898d12e224f44af42e9904220a41e683d3103e24f440d404f814a167c1538001009e0812158c94b07b2205a147c2df1dad013e15388f10f9e029415388f1051e2334174892d009e2364158887a85d716e4654846e85d3236446288cd05d2226a158c61102a60ac417542e98c22053415b8d370d121a8417482b186ee18e2027c00106260c8447c890311e6013c1548bb5125a23f444f855507a602c2027c00111e615ec47c89030c26013c44f892d10fa3504158404f8002184c15b804f12660ac665388fc851f02941538001056223e448188f307620a3c496889f056e013c49988fd1d66241a1d8c00111f2) (q (ReplayFast.packedGroup 6 0x1b438f8a51003a25042d98aeb14ee0fa456f803b15460064569855d07f6363c0d78da705062c0c6d484650be101b601d8aa3008a0064569801d078a0f2c1ea8adf15d616341f4841d14ee36a415b8b031b4e19e45d881c50836226201dc01915a6163c0f481dd03ce274c54a8ac3003a00ec1e283cb07aa2b7c57583e9083a29dc51781491bca195c6098da71b522c0a01dc03b14a2006456981dd152a15740f489d303ce2b0c0f18ab300e62b7c0238359143601b432b8c13015501b600c8ad3003a36ec2d9806c8157006456981dd152a069c0d6407380322b4c0f489d3003a079c56181dd152a01cc32b8bf118261b6c0d68da7088a2bec10d8cdf160501ce00c8ad303d2274c00e80439b761ae201dc01915a607a44e9801d03ce2b0c0ee8a95029e096c33f865b1bca28bc35d83cb0771006600c80b0804307ec0fa8ab300de2a5200cc01900422bd42b1803907e20e92010c01900420f140398aa300762b7c2bc870316060fbc5758043152a1c94370815502961b9c5618a7718a2018c1628e9f183d010e0398043154501ce0228021078a00641f783db15d62b7c381815b160501b653b82c9145d010e01d81d91586006402188a115d5010e56f857900420f1400c815500e6196c38186ed1a722c0a01dc3db0043006401c8043182a2a5401d8019176a2c0c01089d30036369c60986e90cfa1bec146844508c608ac1ec8aea804302ac01081db152900860368aeb015600ec00c8bb5160623ac47680c508d2008460986e90dc23d6c56f402180322ed45818da700421c82062c0190072010a055c0191b622bac05583d901633dbc4e940ab807600645da8aa30af62c0c2a980391a7202c43768a770cb602ac49389d28157376c575403b80322ed45818553158600ec54a8db7088a118c0f581f103b22bac55989d315460f646eb85cd0dce1bac3768aff17621b5432d8d270f0a28bc50d842b05921a1c2cc84ba80772b0c055803b1545010e7118afa807707944e981df156600ec00c88eb11da031453b80431bbe1c82062c039018a22ac0ac8063058a04ec009851f1872102422d40ab958600ec00c8bb51606154c474857b00de2acc0fb89d3003601140368aeb1bae352437486e70dda304c5d8865b08ce06bc0e4807105120a441ab820d02960c2201dc01901562a8c0378ab303ee00ea055c01903ca00ee4e983d9007501b66d88018807736c4575401981562b7c08d81cb14ee00ec0b18ac300322acc0368af514a20fb45818dc7028a07044e9411b81562b7c0b18ac3023601b457a8a51078a0fdc4e980470541072e0e5803b823601b457a85570aa62a5401d8b028397058c561806d15ea29440558adf0236371c4e9802f189d02ae08d83dd0516046c1ee816315860064559806d15ea294405589d3005e33445818c4f14ee05140e0c1e1154502ae0558163158601b457a81c115460f7c15241c182360f7447588ed110e104c24084308157058c561811b00322acc0368af514a215e42bd857515be2a8c57f83dd03ae227444381e1049e2a5453b847713a62fd462580430286030c15a80aa82c70064559806d15ea0af400c8ab302c629440e58a9507ca11ac4e981c1006a286c1f68b030cbe19e433f865b1b7a28bc6bc86ba87db3b0408d41c183962a541f2811b03822c0c2b6846107de0e9a0e0ca510cbe19e41f681c088d700640fb8ab287cb072c54a801915660f7c0fb89d287bf01b457a81c3008a0f4456f841b07ca19e45d883df03910f9608d8a510cbe2c0c1f28afa87db216457d43df883a22620e5c01903d62aca08dc0191566046c56181cb00da2bd400c8ab302362b0c15e8aeb1ede274c1ec8a510aae0f7c3778aa287bf0064559811b03be2b0a15ec57b02c7077c551411b82362b7c0368af515d63dbc4e983d900322acc5288163152a0a9460b860d154615d415a8aff049e2fd20b1c11b02c62b7a08dca5115d63dbc4e9806d15ea0f64023811b15860a8669983b8823701b457a8a5115d63dbc4e980191566046c0e5c1eb1529046e0a88724808331f4551403b88c236da00cc019145e01b457a85cd0579006601d801907e6274a00cc03b078a006454a806d15ea29440118dbb0cae2bec609856908ce086c5f2846a8077006454a806d15ea00ec4e9804115f6351c50d8ddf0b9a0f4457f841b15bd00ee0178d5715f5006652885710076007c00c8a1b13a60fcc150403b8076274c1f98c14807715c401d806d15ea294408d814f158607645518d270d16196c7a383c50749046e60a811b07b62b7a08dcc15078a379432a8c51008234b2036ca510faa28bc0368ab30a7e2b7c08d81cb1545046e1f689d300320f7c3f28035152a286c10f81e71586046c47d867b1bc914fe0368ab314a236b41f88a1b0a7e2a8c60a87dd152914fe1f8806f0517305454a406d8faa29446d681f914362b0c00f81fb13a6046c0f781e3152a0a2c5518a2f008201b432b865518262ec40d481af043614fc57d81c91d3222623eaca510faa2a540ee8aa303de2acc0fa81f313a62b0c00c811b10aa39e457f47e580760f7a3eaca510faa2a8c0f18ab31b5a107450d8adf0fbb087c01181e913a6011c0f38ac3023639fa3eac6bb00de2acc0fd89d3004623ac47687d519f20f3c57583f11b5e30b23eac14f03f22b0a331c0c30cc507066bc8ade8237) (ReplayFast.packedGroup 6 0x1b8431240b98df602e407d41eb859232845708a7900aa017c4ea8aa50b0e31ec49286c7158a197415182ef152d03a61a580e90309036e395878d0ee6036c0f540e9897e03a426384a701a607ac384c77109ee1e2a0f5c72b0f1a07ac3b940e98696061425380a902c6138426f80e901f617dc252810d0c4b39843a640fb9e6a14b436e86250f260d84174874681d303a407d46fb8f260ba479c8760896b12d43944625973e1c4c0cb86250e9d1bbe107826b046908f648f823c8dc3026c37046ed994a10fc2138eaa8dd7149c21846e9969e2a240a589e88dcf036c0f546e3968627a41e58b48845708ac43f46e1813a39aa36dc4e301251b46107826b0da1177e21e85de8dab3aac25284a70bee0ba2368c34b1b710a3e196828e8c5f04a431746c58a3614242938c811e0e14bc36e85bb015221c42788ed28d770634165c09b05951ae63d384b510051a1e2dd8d3e8cff146c0c78eab09e2397436e81a68cfb0d2c270843f02c62e5404e81068cf7016c772408f869603ac07e8ca5011d198e18b8e75190902e628f8371175630f409680b887cb39941a68e67024e147c2d483e5177a03c471d84e10136022c00984a700c23aa44174657903a14ba323c1291c25191671787708c5f04840094623859e100a047c0fd011d186e2d486139cca0c547338127016a3a2c1528e448c1b0d2c45e46019cca0c540938cd71d0117c6138884e89d7003c003810685970274009419d8596176c75e403b86e2083c1a585a90076067405c8ce509d62eaa01dc11d01c600ea2e6c057027d16ce1a18bd48b530d2c77a45a199621b8a2c9c2ff04e221a22bdcbd91c5d034604d84e11d1633940684579868a2f522b8c26d100d1576078816a8a7f184c61442c589fe0b12232c27108c913666e48c391a6912ee56a84798a762b22235c33917d911a6280816287733b5436f42e79bea13fc0bb86110a2e0e541f3863505ce10541dc8e3709f511961b182f310d110a62de842888c70d0c6bf82ed0c0206fc63a445786aa099c5cc8918885718d45fb44298666099c5d243e98a420fa20d2c51f1cd606921ffc3bf1d5507762838f56833f178c16f81dc8117022c0b48d530052004a047c51f086e14040bb819f17560aec735831b011d03ee07d8ca487db180c6c3842509490fa6320862e87cb10fc09680e91ac50f7e1b38e24833b0dc405c819c87bb2ffc68943db868a0d9c2c943b98a6613fc6b481770c220e5420a8456873f0efc042438d9a3610ac75f40418a2601021acce6b15210d5e00b84fa86130dd471242e1874a1d22162c34b0cda026c5ca809d07190a4e31082b505250af61d183a1000e3cba152c0e31d150a8627f834b0cda0b245ca42938c1217e400c429184ee0bc4484428d89c23aaa145c3331ce50a2630184a084af18d429e424f868231da115c22b16ca0f2c5bb422b87ae0f445ad41ef84ce21920f5c4b51c5e114438784d90d9619120efcab7157a0f2455c41dd866625cc30d41d783ae0b8417187e083af1e7416f87a083973cac73b41c980a60f1c67a8ceb0db50716135881883830cbc79f41af86c609bc4298e4f039a0c742fb862304ad069e79a852e831711f423c8a828207004c081810701363bea0b1c34b0315056e13a86d082b30c545e8414595062a1c23c8a8481bf05140ac879501be1e8a0acc0d701b61eca0a2c7af0f3603643f1411b8b523b3a062c02900aa321c41f8e3481630a4c6d081ae815706140c3830b09be30f2044c44b0046198a039c67b0cbd01be6a5818480db04347544045884620ea021c42f002d010621b84bd093d008622d839f1d0d007602480890c8d00660108af500322b4c00e83d713a60f2456f841b15fe010454a81ed008501060228ac3003a0064569802115ea0f2456f804107a62bac1eb89d300de05740b08a7714a2312c33c8bb11a1e2a8c0f0806d156501be0228ac3003a0f1400c8ad300422bd41e48adf00820f5c4e9805b07a62bac0368ab303c22a8c68c808514a2002c62586791762343c53b848d083a33fa036c02115ea0064569801d079210a456f404580422bd400c8ad3003a0f5c4e983c915be106c57f81f700871734559403b900230f200ec04500322b4c01d89d3003a1bb432d806d00862b7a036c01915a600ec4e980211e522bd2022c01915a6008457a8555195e168456f804180422bd42ba83fe8077008457a804115be15e401d8aa300322b4c0ed81e5152a2b0c0228f5f182e1f32022ca7700a2008457a8019125e2b4a020c04100760702020cab300421c2201dc03b15be01043738bb10386106c20e8a2f009602aa020c02115ea00646a28ad280770064569802115ea00ec36286ed1ebd00ee0108af500a634b2010c04113a600ec0108aa280830104561804503e62a52022c03b15460104561806f03f22aca020c03b1546011400c8ad3003a01b4020868b0cb61b144a0807115d6052453b83e9018901b60368a9500322b4c00e803b15460f2c1ea8adf15d60fa420e81ef14ee2acc4ac8a2e8083010456f803b15460114039841b015501ce35d804180762a8c022801915a60074631803b008101b601d8aa3008a0064569801d00da01cc32b8655182631440d68da701621074062cc7d15bd02c6581856104362ec401d80ab17ca2bea055caa315fe22646d1407380762a8c022801915a6))))) (q (q (q (ReplayFast.packedGroup 6 0xfc293873d014a1d340f7876680e303ec038874e83570b3c21b802508ee149c32086eb078a0edc65a819309ca2b840c68d2f0d7e1b1c5528c130cba0a0c10d81b3152e1c540d582ef15aa155c4ea888f15ed0b3e06d8aed004a11dc29386eb0c7e0f141db82d115ae18a4573857f059d0b4600c80db0dd60f140128477076e2b5c2c182cf875a1afc6098283043606cc5498715035606a45648551002a0ea2166c52710790ad67358e448567163425042a3869e0d443e9425387de2b5438a81b3152d029626383b702f20d1c0938847014a13842798277106a1a7c37641d787922b8207dc5090e35009623b8025088a10dc03c80fb0282130437583c5076e13940958aed15c206c6369818c833f0e7420140fd805e355a07dc4370a4e03ec07e86eb097e064e1db8ae1078a0ad465a84e505a211d4552418d875e31f41d6804d154a15fc518845f160101c6285852f0ce21b741d88774804b0094163807082430f445be411982f63aba05cc02f007205a2038c0790dd60edc012803f08ee02e4272843f00e10296272843d09ea13cc27083b709420f140c781191d36193c30384e90b161bb405a807f0149046605383751db902e61db8477024201c65768ae1078a050404189d5008e0ebc363865d00e234ac00a810914a502964dc80150282146c23b82cf1b8600e405c80a5075e1b0c36382b30cba046403880c31365029652c8b0d014a27ea05cca8d15162a0463089be80f3149c320402580f2149c05c818d0c7e00fc10d83c5020a294c1db8ae100a21afc01285b91609014623b83ad075e160c0288192804b2fc460980250dee2b546e18a96831b149c0c68e6900f218fc57686b91e0a1b143df40b9807e149c26b80b8831b01e429380fd860203a46b940b9820a12cc0308a4680f3149c0eb406184a61cec39380d70edd00fe1a5803f00c210dc28080fd098203cc05c818d013618bc272406180c201e41b786030a4e0fa2099c611041e1a6203cc03f0dd6131c09980f1033e139427082a300f20bf40b6419f80c200fc425810d0e9a19c43bb41338eee1dfc3c5819f0ee100fe03081b102ee184428e84370a0213ec07e834b08ee102445280eb172a058c07d8103007e0efc09982cd01d20c0425384b91572383c65a83c5075e2eb4065805700c618ac3638a25044a270c54c868d0dae2a9a1a6c78b0ee21b9c39441b18ada149c2eb84b509ae0f1466980610a3a11dc320874d14f203ec5708051075e1afc609839b0bf606c42b38231080e18c4216834d01520f920d8c283043615440df8a9703621c5400d8ad507ee27521cdc2830a4e1904030851d04360e6c25285bf0b8a10f42a781bf152e373c38a8ad48baf15b467980608adb12d424780db021a01842eb85270ada0fa22ebc061096a123c293837507d115b61a68f30896b149c06d864115d911a61248a9e87db0d2c5ca43e58a163c0a174cc391b920612167c49d086210fc31142c7898e1baa099c133058d0b3629380e906022aec25f8430858f14741f641d78c8203ee62280fb01d303a40eb87ea81d3075c07441938032123c53c40fb988a0b32074c79f05ca1f7a047c2cb02c5018604780e901fa018405cc19312090186074808f00c212e405c88351e6a229429686e50d661dfc3a687290f6a1dc205cc4b9017103a604780611e1e03a47338f350a5a1b7c5d18eef0efd03a678785270c7603a2047c061069603ec28080fd097e023c48280f3196615b40c6809b0c5e0b1c65485d71a9a391416542c781fa0d2c28080f3031a026c3178cb3097e364c15185e7059e0eec6a68069058e05b2047c0fb097e03f4280834b011e3cd445280eb172a040c1dd877f0e9a1ca43b88353115a1aac4168792811f023c07dc06102ee03ec2638e670e9a1e4c1f28469076e1e4c41182e888d31e4c08686451d750f961db806102ee03ec73384c705d217dc6a68d1705450ba63a68cb7021a19fa151c34b01e2364c35d412589c2365207dc52701b603ec6bb8793024a2f04384412581f620d406d8f350a5a1d3436e87130f262e7c37d85f7076e3aec313810d0d0d03ee06d80b98f26142429686e50d661dfc39488390eed01861a580610312018405485270c7602e407d812483d71dc4717878a824b16e4582808b8f16178c3b84061811601841a5886b01b6149c31d80b901d3135c57640b9876e022e04580b901d2049448280fd0327386465941258a4e18ec7878aec81f7149c31d8f0f01f60492074c0e9017302a425380b90c36049679a852d0dba2e7c3a68e631b6a1e0207dc23d07ca2b543c683990f1102e6253808b0152149c26b843708d202e407d85f7111902e63c982e90efd022e054834b0172022c0f58125120a140407980fd19660634654809b0c5e1282092c1930a3e211c0928127096a16a421e843f0942026c30382cf0c49064e79a874d054617dc250810d032619163c586731746191225ac84709c2058a151c8ff0f2507ae05c80e9869603a404e805d10d5027621b8eaa811702e41e285270c7611dc151809b013a07ac25a8d930c5e022a312c5430b160ea420144b5914a03a2151ce3b130603a6293863b15da036e25a878a817302a425384bf098e03a407d80b901b619f428d86d50efd02e605484a701d203ec04e809b078a149c31d834b08ee07ac5ca80b909c2137c75440fb821a) (ReplayFast.packedGroup 6 0x2e8c30b406386de18441a3827702ee0ca41088cef05da38742318f23112a018c6134397881a1cf42578507077214b2181c5070be60c0c5f6406180da1e3c283806085e706cc37740a580da02943c784af0a4e18fc57686eb09a60f1422283fb07c60fbc1fe8af715c22b544ea83eb0aaa33ac68240a5814a01b43c782f3095e141c1db852a85e70bcc2938e7a85e701b43c7850708d61fa2052c2f301490d86426877685e701b43c784af068a149c1b0836705e50d86036878f06c212bc203840b06ce01b43c784af068a149c179c63715da172c26940a5881a1424257852d0dba1c4c42680a50a5a1b7c33483ad1ca60bcc35a872e814b103428484af0a521b74389884d0dbe02942068509095e14a436f8343089a0e5c76a846b0e65113628484af0a521b7c22786830899113e1af8730889b12bc284873d10be1dc2206c06d0f1d102e036878f06c2149c1af8ee10e850d861b085f281b70d742f9406d81b62fe403642f38e5e1a543a941af85e606ba0d3c33317d901b6036879700da142c0088f570f3101b63a6850b0a5e1b745cf8c4300da036c76d877680db069c3a686dd0f2601b437544078a12394c3db43db86d631da1dbc6df17460eda081c1bf02050ede62087ca872f0bb412040db817a00441db8c411eae1c3c282850b0d9614c406d874d07b60e5a1dbc0110eb50eb67298754872f1d6c37a873c80db0edc0364363945211a4573434d993e3132036c713173e146c72e8ebb10c613c40364087990a021a062c0c519890a9607782a4860f0bec2ae42cf85fa1832127c363049d0a4e23b8292857712b4444426380221e3a0e2c20f038909061368b6c842f0be42dc42138a363c4a0f8c32f060d07661a9844e83a71adc4ca41b787a615ba09ac5b51d4e2cfa07dc0c3003902f63b3877f06a2099c27c40ad86a2098c756408197560c5c36d82ba804b102c10b4011804a00440408df6814b3b5439a4081804a00442d98527004a0044040826d068618dc1f08d1f1db602f45eb859d014a01ac0994081804a0044136834d05f22db2038c58d093501862358770802300440128de300e200941a18271002239b403080810d3a1baa040cd83026901c601280111bc6009413880110dd60edc28d83c500c210dc25f869d093634bc55a8a3115c235545524061804a00442f8834c80bf09c41a18e2c8023009413883431c5a00941388343075a01c40128271068600440f8805f00aa12e202fc01103ca009417f80710a4e10c402f83fd059d017e1db807b078a00941388e4b180e10fc1f983fd089a03ec23780da8023009417f807104e20d0c2938081026a1bac34e80db0022017c0ec84b880230bfc17c81350d3a02b41db83c50a360e041388343084611d41fd80111d2601844d78a45141a074c51f408181021bac01282f905fe1a741a64081804a0e04293851b01022ff431b4081804a01c417f82f90dd60edc28d82710a4e0d3421b84bf093611346738ed3080a101c0408203080606dc1cb85671e6a14bc36f86a5081902061f886fd08d901c6734802506ce09c41a18071071500a60da863718fe00a40ff4071848200941b38253004a0d0c120851f06ce30f409682711cea01c448a8527036a0ebc31b836702f2184463f86eb0652080c2d28de71df101c628f802506ce30f40968663063a084c17c85270c6e31fc0388081086101c60da802506ce147c0bc82710686080c72086eb0b4a159c038854f196a177c25f85b8814b0be4136820f0686176c7798ee30dde02940ec84a311450ea61d484a0807f18bc01f44b9988e326411a44a7821a129c78d44b585fe081a259c0f702e111d65568a9f15ae33ec573428982560a22238c5d51129117e30887d0889b0edc2708e5119ce32d21f4c12b05a10f9628e8d86877f151c5ee43b1856e1f4a1d7c1b51c010eb61c5836905610ea621e860685d710dc1cd82eb01090e7e1088092873700bc015846e85d7015c02d8e0e805300a400381b5181608e477b81bc85a3146c6c386030c290b3e1db84a109ca339c27441a180b23482008c0ad002204d40bb867d030a0684252863700be3bcc2ff85fb040633bc0db854e858f0bac23842538a3630f40968ca4813f0ca404f8ef3093d063650089e9031a2d3a09ec13d135e270c0a989c884832024012423b8a86361211bc4f5013d07be42b8ae9089a2b220ebc7f715ad06fe0bd8680837b37b411c41b1836631d45e141ab97ea3254250419389b638d20c6c15114a903ee5568a9f15ae355451440ad80223c7408340a5847615ac11a409f89e63ba4194408780260b2c049407989ca0e7c7554071887a3ba4677854e807f131c272402580f2009401f8737067e2fb47aa85090e8e35b43c0405183ae2bda012c527007e009402880790dd60294120820f076e2b8423b83c511e223bc5e0818d0d82198404386bf18262fdc5fc851b013e10dc25f8e0f196a04342fb8070814b09ac028409f841e027c28d88f1068e0a0c28180ad037e16c42d580a5023502b610d8a97046a1c5453f8ad4813f0a0c10d8015037a06a454b4087868e08dc11d8ccd037a027c5188087009a02b2052c119016d014605282c7004a029429380790dd60f1425f8cd315c2014435f8c130506086c12940a58356050423b807915da1bac1e283b715c202942228437032606c2052c6eb004a)) (q (ReplayFast.packedGroup 6 0x114073829f0f6e142c002852f0dbe2e8c708846b0f51039e02c87c903b2142c02c80050cae1f1202cc05903b1035658787f51671007600e87c7003a011402c87bc803b1d6c0ec850b003a00143b886b106a60cbc739828f1d5a0b743bb82610256218406a40ad82562ee2030c6a50d9e103a00ec061003a045c0798d13012a011407382cd0159045e03080450f82011478485071ca5039e0d087b881bb0d3c79e40ad808a1f0c3c781d9015a14ba06ac0050ee20a3c3bb86ff032902b619786dd0dca1acc056871306a639cc1bf82dd04c21e4c1b0868f0ecd01fe2608bca803b007403f850b1eae1d5a03fc117003b1d6c0ec850b003a02a41a98197173e1aac440401f823e039a00ec77f03b21cf4002801d00fe1d4c00f82611d4e097468f81c30bee073415f875480ff09a400fc73d10ca076200ec50b06620014439875d0ea6115c00f87510eaa0074130807e803b142c198845706a619641bf80dd01aa1aac356801d16b901fe17b807e83b301143a6401d973e00720cfc12907fd045e02287bc803f0a3c00f86aa81570b7c0ec407f9a060c7440c40458a4e02ac08b8045053e0f7c68d80a300fe02ac293824a808b149c08b804503b901fe05d80b501ee10c420e839d00fe067c01e81f302e1092e266843083bb346c08bc0ab022e1e3c2608437024e0ffc73380b501ee05a403e860082e72fe43b3411781560014293811703120c2c07984310a463894266839d00fe2eac4b78473083a10e42ec819e822f045c23b8bf91d3a1de41af82b0822f1cf40b98bf904f60cdc13a85070f261d9c38c875a815702ac42581170f1e141c0ee870f0d963c3429441dd98821f2208bc0ab109609da055c78b03ba0014293811717f209ec125878f10f2049c2dc863b0c2603bc05580330be9092e13d84a909ed045e125811704ef1e3c28384a917f213b413d424b97f20ddc13d8e9d0ed23c945df877883bb1e2c39e8bf91db209ea0cac2770ecd045e43c87fa80db0cf45d240058506092c03681dd05060654002811710660d6a002c283049601b43b3835b022e05041788283049601b4181876706ba0d6c08b84450a0e05043d587c7067e00147774303822e0a0c1ad824b00da1d9c14f81410eb60bc639e835d088a141c19d800517b5045e141824b04f601b428381171eae1eda08bc283049601b423b8f0d0506092c3b3806d022e141c29686e50efe1acc13bc0ad0eb5045e141824b00da3624141835b05f6092c3b3835d022e01b423b85271e361cf408680f1060e0c0c04184d0822f0a0c125827b0e9a0a0c125806d08ee1d9c1ad835d022e09dc178875b1e1a20dc78d86df0dca043433486b31e2202b4069877f068211c20cac24b04f61eda08bc35d0eee11dc29381171b163c6a002c7050e1e2e7c3288195173e00140cb430382e2129c0b3401f86a6007a125c24b0eb50a465fc87bc84970164125401d9d7600746da424b97f21d320ecc11703b108b601a8e18808f011c116890e81b727b406d87ed0f621e9203dc2770682092c4184069839e01ec03441bb875212720c0c5470a86183a0bfc5070a5d04560f680ae80db1e3c03680110b6a149c42d406d822a142c03680110b5e02f65d18e11060501b605e806d04c605fa08ac76704f60454008872d0cd61d0208ac06d0ece09ec1318e3b012a04543a0417f9c762ef4271827b05f633242938ed30b5a3b0c26f80f102ee0d041b48291181617142df8c190a9e15340dd8205010610c208ac20d04ca168462040499e1636a2002c049000a05fa00fc50b173e21145c8819703020ecc08a801f00390ac63ec860900321f6c2fc87d284f709ec3b8428598222622140c5dd050109ee158835b0a4a0dd4142834105f632b468d8c7f07be3c640dc807d0d3e359c102817104f639042a68da9099a17aa142c2850efd0ac61ad82850efe0d9c158870a86b700a439443358bf21dda181cc410e5d0a161428766850f06843ad428586a20a1413182670a0e0ccc61f428586a23d043ad422188fe2b8210ec53f0885082619a835d0411084626084b2841308341048285043a0842104c667050e082411042f38016001c09f42ed95ca27340a88a4a85cf291c51d814b135d090601c83a4844b0c3430540e784fa039c70a421184ca374a0d2c409034903d613a82df06b5039607280f5002506c62608d4e8343068462041a7988202640d0c9650e19044e0d98bc30362170448841118a7a105c24440fb8b8e166c3e740db93da1fb430240978a220cfc70885b71e021c143878097173e194475d8db501f639f2061c63507ce145c1ca861102ee13fc1738805082a396a002c0c3000902fe0bb834b026502c61a382f2814b156c0584061865e09a47ac40298052103428381a680b3142c7ab402980c200a420684af00da149c05288a50b6a0162052c40d095e141c29686df1746394c708872e80c7044c088874480b3134c572402980c601843bf8347014a18440368369005205dc02c85251a3639c46798e7513362eb44bc8185044a2e7202cc78f095e141c29686dd173e01643b282f90481016606d874c805302940368211017e01b405282110a4e17c4138852506d20d1c17c81b30052323402c85b1034215244c442118f1e12bc283852d0dbe2e8c1818e110e59018e3bf8061014a10341cb80630bc212bc283852d0dbe) (q (ReplayFast.packedGroup 6 0x54450141d3836e154c6a88b5a8393298c0a88a0a82ff074c753817f165a2cec0db8b3c817f07143bf873d0ece1e2c1518267017d07163bf82e30eed00fe01f81bb898a001201fc005024e00740e2807d1cce380c425803f0a3e107425081bb0b16036c3c341c59cce049c28f8c37194900fe42581270172049c73380b5194a10fc01f8eab077a39a42c28d0b0b0a335c1df83a6838730546b8416d98720e8c017816c81b303642f2418b83162d1a0d6ca71139a050c52541a18a223c020a3c2e7028e050c0a88a6c828f27240a389b4833b221c79041998a2e095a0cbc437087e041a055c349137602ac68d82c919e5065619d8693044506465078189943e054c511418584de1d9a0bac5410009053e55f89cd029e292a0b1c3530aed057e20984fa82b70ccc710415987f2316209bc9af139a37ac4e2411d81720e8a08bc3bf17c101be003800f00de058a07ac73d0ee23b643c540f3838a108c77340f1803208a406f8a3d1486291442b8a47039228fa077c20f1d2a2f3a01dc4ff177a00ea010c00d08120082071c2a119e502fe19883791d11026e014801105fa0b3c078878f04f238ec2d4809b059618bc03b816680eb270c547801b1196233454c82050b0e02fc55b80e3144a31941f88dad079e2afc5088abb183a01d422a845d1582105420f40e3919623341f88abf082e108460e880b086213f427d8455018b04f40b88728817f161c19383cb0caa0bba05bc3cb1b1e06b2055c4ff12b9027e2cc88b500310206008878f1cce057c732406d8b72022c3c3878b07322d9a034c3730b9202dc10a404584521e1a01dc005003a00443c7804509b200a42da878700761e2a022ccb31caa08b44824029805200443c78045098a191c41f40458052164c1b486371bc500a6002883f0b52003c01480b70052083c00280110f1e144c27f84c50a7a20fc1a58069002e00443c78129001e05dc31c8baf008a027a034c129077601a2022c12905a100a600280110f1e144c27f84c50a7a18e41a58189172a034c41f81291c120ffc1f4862909e2395c35382dd00da0a8c022876700521e2a036c76b0efa056c3ba40118022011e7248004808b19b404a8c030ede3bbc38686c9085e34243b6401180221dc201dc399159900762178004802300442bc8011003a00ec0238bf9008a1d32023c03b003a1fac3fd884d026e1c5a022c77701ea1e4a01dc01d0076300c0c4832b0efe1ddc3ad82df069e09a4710403b800a145c00e84ff00220114036878b0bc61ddc3a6834f0076011a036c3390a1e01b405587f080db0d4c28781750c2205dc21a85e31c5e1c1426e840509f6016405f80478eee1d6c16f8618808b001400e851709fe00440bb87f9086a38bc3828291173e1fac0ba850f03221374054840506450076002801d008a18e42dc878b0bc62c12022c4ff099600ce31c8e04803b0014701874d000a00743bf851700220dac01986310b761d6c134806c8067001400e877f0a1e004423b875b008a0c34187803301e6132c72a836b039a0bdc13f82d5171e05c469880c504bd00ce1a981eb0e0a2e7c019404584d2143c0ba85170c2200441b584ff08ee05dc4dd8189172a02543c580e3086a178c324861f080a082c10e84fa80670dac0e682f704fe0b4c16a810d1a622f340cc401d800a004423b8177069620fc2d48133001e0072008c0051c921dc40228117000a13fc00885410066168c26587d68067380c2a08081050633cc68d8c7f023a09cc2178ca501de34d46628035006605643eb40458022001422285e3008a0a0c2dc8047022e380c0c240478a82380c0a08cf31a3631fc08e82731d4e10bc652838d09b200540778d35198a011a0c2ce2f0e0a1f6c73787d2822f00440028117008a150431c8273026905fe31c82731d4e2d020afc30b18a5045e2a08e030506050468d837518fe02041398ea7085e38941c6801501de34d404a8cc5006600d408b81590ff206843e44159899611cc5ef8202822f0a0c22285e30b72011e4f38b17166a2cac2c383cb008d011604080108053099c42440118e9a004400284ff085e00a46018e55012a0a1c3b3402986a605d43c587670f0e099c21a84ab1092114410480d307da1d6a008c00500221d1c3a1829f01861d2c3a7850d0af62462008c767000a1dfc061850f06723c043c940058f2200a45fc815f06b605640088045022e00141ad80290ae200440af81590cea18b43f540118052045c002820f06b615c41a380110a4e18f447788f107b5057e008874f022e00141ad80290ae2149c008863d11de23c45e081590a0e1de43298960823f2e8c777404585261eea014c76700220d7c3c9401d816e00a2008c011003900a668f85c900890076014801c822f045c3b8401d822e057c00e826302fe1d9c37286b30db10076002801d0e45045e01481170672047c131401180220b320afc0110efd0566131801c802300a4008413797463b7a008c729022e00441b4859280231cf408b8011067e1e3c08fc50717d9045e00e8728808b01140ac40d18b1e0b62040c0d101c60a94040800d059503462d48e25062a0d2c0c280d11729020629180ef01c60a94652808081cf0cd43c940dd80ae04da067c30d05ad00fe21f803e808b057c02240a5865a037202cc0cf050100a60a08028808b0c740ce40238046029200ec059003a) (ReplayFast.packedGroup 6 0x29ba0d2c4fd0b29068e5948b31027a2cda0cdcb2702a62c920cac3d50f0d06461eb8786831f0f4c3c3418989621e1a0bfc3d10f0d05661e7878682a70f343c3414787961e1a0a1c3c90f0d04f61e38786825b0f643c3406f869601ba034c3f50259012e00480688067012c01941378ac6056209ac4ff1a6a00ac38041318ac60902097c4b70f0d02be6cd82a9015e3cb409f409f813e2052096c729099630b2090cc5d08a5045e3b880ff0f1504463bf810585ca1dc2064c0c9019a029e0b480a681e313c421f839f0025037e02d8413018e0f0a028c78700a22b5206dc0e70f1d02fe5998a21043e2c2a05dc1c50e5102de1cc8786816b10dc35740a7828e1ca204cc47b15b902466db8f3680eb0f94262841b051101761d28f610745015627f8d35172a38d402a81a280a733cc02e8d1a809b012c5d88032807b151c491403781220b82019c5811a75000e002803d006e39441ba83670066001401e8053006e35741b6836706e200fc394818f08ee123c29d8019002a07145188b0115c22b142be804d06020ed414181b90d7e1b0454b8c130cc206a4001821b04ca086201bc053007a0db41b3831b000a066c217803700ea001401f851f02f2105c29b84fb090614ec00387290032071453c8ae1158a294c0a187f30602275435f81b91c6a00bc0fb8c13152e287456a8d9d156901d601b803d03360db41b38371061600fc28f8e0f1d5613845ca80be806f001401e842f0336014c1b68375005600e401b84a10f0e045c06d4037800a00f41858053006200dc01c802b085e0db41b38371062e00fc3c3853b0e52071411586e303f208d409a4053807a0c5404c807500a50266002851f085a10241ac40758a3e00f40cd8ca5087e12941ba836d000a3aac05d8371085e36c401f808506ce14ec1df8be10456026201ec03d04a600f428f81a50859014e05a82b5194900f60028053085e03c401f803d00ea001428f8c3d1a7a029c2178bf9013101d60ba83410686041406f85b501461ce4507403d9cd2001c5fc80b703aa05e400280530626147c61e8d3d082e076421780f1007e1ca403a817506820d0c082803d182a30b4017813d070a080a01ec0a30b6a041439481110b4e159401e81fd025901d6734800717f2001428f8c3d085e03c401f8075125a38d469a80be80eb05e400280530626147c61e8d3d082e076421780f100ea001428f8c3d1a7a029c31c407596c230b403a89d4816f05e400280530626147c61e8d3d082e07640538e6917f203c401f8121016e1ca411d863902ea0d041a18387020a028c096c8b10321048621785430742138427f85390936162c05f83410686041408880df14a504460518110817f02fc39440f180a60c4c0028179018e105c69e40918e9200e45d440538122014a04cc7630f1210a43bd40919bba00140538d3c80eb01d45ba83d916ed01d61e7812080a700146ee813100a60c9401f872902f22fe469e80b5082e01d406380bf02f2001402983251a7a105c0638ddd03b2094c00a80b500ea2fe4217812f02620c7401f847701220264078892d005e00b409680df0b7229245238a4f149a290c2ba81b6825b0be415440f181e2085c2dc8f0b03aa2e9a078c0f1020a0be476640f18e5204f417c80df1492293c52285531aa102663948099185a04b40f381f305f2085c082811701e104b609e810500923b32048c00502f2014c1928d3d082e031c6ee81d9085e024404c8c2d045102660fe81fb07150246002817900a60c946ee8d3d082e076405a807504a610bc097803f0e52024471a802f025a324c29c8c970132075a096c02f022322c4326409197f204bc0988325007e1ca400280db182a00e409e817f040609c41c480911bde15141d040c789fa325a04cc4b70f15014e029804380860012029c0530132001469e851f1cd205e420b80c709f637cc11b40c78a721c7204cc0050a3e30f4029817906520264271853903b20e3c0e982f9019502660298099000a34f428f8c3d025a05e4194841709f610f477c40b7800a147c0bc81108133001469e851f187a02d403a80a7007e1ca41c7838b04c2061429d85b5014602dc04c875d067e38aa04cc20d013206240ca40b78e7e1cbc19e8e2a80eb13fc1508c7080a7001469e851f187a029c0bc841703b207740bc80050a3e30f469e841703b2029c0298253085e39d47348bf9065200fc06584950eb213ec27e87830372054c03a8eb1055d01d639480d3018e33dc0ff8273043602dc09b8075157104de0aa813713822fa44e840b795ae27245498ac9016e2a7a0a9c7830e52054c67b822882a70abc2f681df03ae054c52283cd1491029e00281791312029c24a84170a72117a029c17900a60ca20eec63903a5076629b848882ff001428f8179102607540f381e5054e150c1d080db082e14dc24240538c72001469e82530a3e39d47348bf9007e05e423b817f00320c040dc829905362c045708a9714a62c142be865f0cf231441da8afd00a608ec0ea8aa483a71af429e417f800a37bc69e8253002a10bc28f8e75187a39a45fc803f02f211dc065848f0eb22c0455285810bb61ca430383bf0476162c1d0817e839307240e98a7b0296275a0e9c14d02aa26da0e4ca7d160e05244ec417f852e0a6414d817f03ee08ac0e484bb14ba2c441268b84839308ac0e481d314c2)))) (q (q (ReplayFast.packedGroup 6 0x3cc071830101d2013c000834b058a05dc31c85170266052c02c813901963b1c60440859c1a1ba40aa814d137d01e670b800480c7106c3e7404f800a00a439480f301c60b14027800502721e3c18080e90a76018c544404f800a00a407980e3060203a429d84bd0b72022c5a94001800a01e407980e300520d2c10782c50da209ac02784c30992100407483010f1e04e41008001010a049600280290e5102160868107037e0dcc30480e6809f001413586d100f200a41a5820f09fe3d34042825904aa016c0278b94815303a4054404f800a003c07980e30052013c07483010b8e2ebc06780a880f3001407980e3005203a400280290da201e402b842f010901e600281250da200a403c81970219049600286d1005219ec00280f30052038c18080050da200a4079826b024a10bc7a64125800a1e3c16280290272051428a84ff02ee0f8412c81810b86171c0f2410f9576299c23d8ab8821b00141a58e1681cf039c0318a8681c711943b88005058a37d4069836504da2f5c16e874d00521ca4061820f1dbe1c1434b8777000a0b0470d85f701b607bc04540cf804e169a03fcbbb000e35aa03ac0e31a35007e00284c5025601d400f843719b63d1427e83ff0826005c24b817d002603dc1cd807e80eb0014262812b05ee0834762807d00ea043429c8017021e34544458b9b019e04240928d10821f04ac17b8005041a01f403a810d002e14e426280d102da078416c812502a5043617a839303c2089203ac10d000a083403e82f700ea04ac0688017027a04942738539021e2bda09ec0050256131417b816d02a5049620984970c863d42086c005098a01d4095810c80eb01d4002410f800a04ac26282f702da04342cf801702a6104c0d18496821b18e409240d185ee009c07f80d10b4d03fe0138be0812f0cfc30e87050e26025c441810d067e220c002874d01fe224a086c78f1b82043204bc0970b7a04360b9874c81ff108c20e8002816702cc1ee40bd8c12036c00c40a996a22d0c0a18b4880533924014407b804e3132030c6351bf100c60028df501fe1e2c00e80051c921ca44ee80951bea034c0ba812f016e018438b86730e9a00140188e490e5205dc054810d021e1ddc7218b9b002e01ec3b340a9800a00c44ee80950d9a02a472186270d521d9c2dd8c3b0eb500c600280c30f25009e05e85a5002e00c42b285630abe15845b48b8d162a009c6d38679176204f451c841d084608145bc8b8b03f607a459f8d91164504f65b4813d167e05241028b7903d22c8c2c388d28293237c20d8413171600cc59181e9110e28240ca8111170504f60fd81e3040a2c8c20d8033171504462408004817b00c40f38ac4806308a429d8031045218d42af85a5002e15942b18539017a07ec0f4811115620564566813d15b5044605e81fb155a158c11484790ac2157c2b281e7006208a431a80bd03f616942b18111002e14e40f4815915ae05245bf8b1d161e2e04122821882b3148420e841b0826358402d825d1d4a3a9c24b822d0c6505262e4822282232d2c31a81110e5200ec046873d0e9a058c3bf4111825e06243c787490f1502f62d281e70ac608ac1148539006218d42d2801703ce158c2af854311be056420d80ad02de1ca405d811107ca0672056cc1b13f9023601f8cad03ba346a018c6370c7214542af88df0b4a005c0f385650ac615142a185470a7602f46fa89dd068a00c411b8c35191e0284761821d011a0524056838b1c5a0d9434881d5085a07fc06f806c815b237c00b81fb070605641948bbb1bc202b40cb41498c7202f44ee855f0aca079c1a282371d8637d40188c8f02ea14ec46f85a5002e158c2b082831e562e7411a82ab0b9e39240fd81e3030a0efc604834d0e52087c57d814903922be412485d3163a156458c40bd8c7215942af80bd070608b412140bd8c72079c2b2855f0b3e091c11b838b04c2174405e86f2848f18e41a1855f0487028c4588a18846f09c46ff423598ea093a116c30b1bf9086610c88b884572aec4e18195156d087e10f8a328433009c37c41e7845a086411581e70abe106c11a824704862c8211ac219083a079c0fc841b04b21d9a116c219083a157c516422b83f2157c55842298b4a10c2111c77f04ce1d9a10fc9ad032a28d210ec53906ad08660fe85630abe169410542178a76054a10ac8d7119e06540f9418b998e062a106c4c50159082e4e68acd028e2b6a104c9d515aa051c570420594122de40a38b6882b305644fc89ff027a27c20acc20516be05645ac4205832a051c5b741f3939607cc4e441a38a7206da06aca151426063c50b40bf81aa056405f419b8346066c0a1818f165d07ce0c789c480932f4c1a083151e560aa407c804883df19dc15341e5882a315a008c0110f1d07660ec81e483d730445f041e5938a272c0a189c683bf30840c541dd8a320dd4720842f08460a142d341d983b22b2c0a38ad883b305fc0c88ac6805f00bc1d281010a86037a0c5c88705b1052656089cf029229ca0a2c14503162d1423f8b4c831711ec0c5414b93862aec0a58a6683a7074c3b841d789fe0044705878e83a71cf43c58df10eb507162018152824b049470541b9888e07ba04ccae9013229d20a9c15315b22b8c09e8aca836f2bb456a818f15ed054e0db8153031e2b1a0dbcad702862b220d4cae308fa) (q (ReplayFast.packedGroup 6 0x6054800f001a000411d80cf1c0e16d420e841b04e2017c61d806b17ea002402d8203040e029c14e8381044d00260068001082601642da82710476107420d8c3b00be2fd40668e070c0e021c00783ab019e002400b83c30082046404780150e52007c25a401597ea04dc1b180d8801f0034000823b0b6a005c04380ad04e201aa006c23b019e01d2000cdcb0012054c00a803b083a106c016800d001e001c032805b00ce0f040538037114a16d4000806f1de200a201bc04f0e02041c050822f186100b600a8177002e013c02c841309f600b402785b50876023a016c01500761ca4004802d00c60542016c67b1c6a002c09a401580ea107400a80370e52002409b8197005a2b8c0c889c8805b01d42098059001200b40e7841b010e005401b8729002e19ec02d8193001600ac0be884101aa3c5c2f78913116207dc014402d919e235c0c788da802b01d401b87290012107420d85b50436037c00a80f1037e0854015867a802b03a400b84f5086e3d6c3c78189032e2a7c5738ae3032200cc0f986850cf6304c00a802d08ce2a4a03ac00902a500de0048153006e00240bd403780120eac00f807704760f0a004cc150ad2351c0cd800907120e1c0de85b4801303f46f580a70ad2355c60e80590b6a08ec70386390b62348401b8d57000e002407e8deb014e066c4fe811b00ea06540604075814e2fe40798074806f02d401b83e502f20c7c1888de90d3e32fa0cdcdeb01fa03120cacc2b131105ee0bd814d829a07ca0bdc0a900c705ec0f94029819e01ac054802909d2018c0a940f1810e02a402c86ae80c7021c05480590d5e3072014c029019e018c16d88870405018e02c8087002e01ac0568413039e0eac01480cf0152084c72b8491183a18e41f082d10c6606ac185831704060ebc00f867a805301ac02c8c15046606d40ca8413039e00a472b80f08053033c05482db110e00a40318222832b305406780a9038a066c0ed8259044500a60148b29166e06544f2417d883a306c67f415193962b8c0a8814d1bd629220bdc12d0322065a0a6cae3032a2b2a09bc12f0f1503663d680d90fad048609980e905d504267938137007205c202ec05d03f6011202ec54303f207ec1208170809707e40624047803e020c03e805d07461c0c0ab814c804f05f411f401f808e009c04181bb02a6020c20d81e103ee007c0dd803b0096055c20e810904d6037c0bd819f031e2af45508af1024229ba0cfca9f14da0d8c1d88aba82f729a455b8a9b159e048615b86f081bf289c514818f1455011e013819f0376011c06f804b05fa16e40dc878a809706ec041807d02d618bc0be84930266104c0e3404781be05ec21984e1009604cc0dd80cb019a034c041878b0f2602dc04b873d0242011c045404b826605ec06f84e10376032c248843f0095042605188b101a9012e01d807d00ee055c041841b003e107431c80130376012c75b81ab021105ee041807700fa04cc0dd841303aa004c0bd81c683ab020c0dd8133082605f40e3c1cf036d042618b81091c79037e0418077037604cc21b81bf02ae03dc00b8cd902fa165c06f410981363354084419f804e020c0b6c1bb02a5009e01380830b4e16345638083004e169c2c680ff02da16240dd80c902ae07a40fe81f503f6007c0cf8019148a2a7455c82b908921fc20cfcb2f16362d145848a5716e22dcc12d8bb3038d058e2c680ce829b05340b18437037604cc0cf84e501ee005c0108036816b04cc05a40718266033c07f807083a30cc478f40c9819e03fc15940b581d202d203ac2f3027e0e8c06481a4800b01d4002406180c200120e7c21d000902360468004839b085c00241c983ae0012017c02f000906960d28004837f35f4002419983320012034c069000904d609a800481bf037c00241a389de001202ec05d000900de01b8004818f031c002405580aa00120cece0b000902ae0558004807700ec00240c3818600120cbc479000906364028004830310ac0024041808200120b9c3e7000905b6153800482c71d240024159872200120aac64b000905365d48004829737d400241499c8e00120a2ce05000904f669a800482730e5400241338a260012095c5330009049625e8004821b132c002410389860012077c515000903a627e800481cf133c00240e38a2e0012066c6350009032e29e8004815314ec00240878a720012042c5370009016629a8004809f13fc002402980522c9c0c889e2805304b40c789e08003001400081d1039e073436880e300520d2c10782c502ee03a4180804f010a049405484f109e60ca41288087087e0334220860f00b102a600282c501c6013c09280290002073418081d1039e1b440658609077e039c24584bd09860e9c067853b0151039e00280010696013c0e682c501c6073c09280cb0c12144c01484ff01ce2e8424e40e7800a013c00081cd0c12038c0928029060203a43688499000a00a433d814a81970014014830101d20d2c27f8ba1000a13fc0bb80590a26127c25284c3002e121a042c005005200040e786d10696083c18a83210206043202cc0e70f1d013e002834b09fe2e540028177069604cc1b985170c2200040e7826b039a083c0df8c0d059603bc6174001800a00a43948005005203cc0718301009e00041628059031a021460381391bde13aa02cc0050052) (ReplayFast.packedGroup 6 0x9c68d80530eb60d4413481f10ece0254059400985ca3bbc38886b306660ddc1aa801f06f5000e0018e890cde1c4477740038e7a00943c9800306663bbc38287110d661d3443385731e3e0a2c3b388b70eed000e22280ef009e0ddc31c80cb000600740044025804a0c141a9874d01561dc40828294804b0ddc1998eef0e221acc0128f4106fe1d6c0798222804f0014055875b020a0702012ceef0e221acc199814106ee02ec1be4023824e005a010c5b71c22179404a871101ae1acc3b886d901621d9a00bc00d002d0066079875a802f00640b74009801a1352001c103001a00ac0548035002e013c0bb8487000601ec004401f97f2088a00dc15301520142007c27102b1003605480e7001a003c0a08021001e039c104400d801a039c0dd8141110e0384014400f82ba007a006c019001a05a400e801b1872003c0b180448037007400c801a801b00640a080e7001a02a4010c9d500d200b457b817f15c1003607380190152012400c800c803703a40a28001000d006600e801f0036000457280210756011c077805b1ab2331c00f888700461e3c5dd80190352036c3198319002e11f40c7802f14d1008e17b82d88043008407f801f0045008600f80210047128404f878e8043006c00f8017039a02e41d183a5003e02740778c1105ee05ac010807701ed007e054801b803a03bc012801b0046043400f4023819606dc074811c8037008c00d802500860b6c07d81ed004e068c01781b6804f150c2a5810d02c205940e485eb055e03d2012c02300362fdc06880bc803f007c028401b8036008e0dd8047033a0eac146401b8106008c17b818b0046020c068801b05ee05ac008878f021e054c5da809904462ad40f081ed039603b4532402380361e3c04180bd01c6032c0748101004607ac66381528047266420d809e8037059404180230836077c663801a80471e3c0128083004604340138c110065009e0138083004604ac086801106de22a42fe8037003e088c01c4037825602140b2810d010607847a882d304fa110c20a8356804f020c011810d004e00f4019cc5b00a1009e3c78025806e0062011c0ff00f6034400dc9990179004617f804d00220094042812b0036057401980bd027205cc03085bf0b221054608831118ad006e00880e7004e01540ec841b009a042c012841d110e0bfc0a080230d1200a400d80bc80ab0044013804d01ce0126067858d0411009e008814100d2004408680e705fe013401380570b7201546db814100b20c4402440598022043407382ff009a009c02b85b900aa36dc0a0838f063201266d881670052012202bc341012101260248d2301150156008810d003d0136054801080932bcc56e817f13a9008e17f8022804f0c347414011804a004417f80270332052403080e90686074a013c02500220052012c1bb004a007401380710192033c249805d05fe0424026804903ea0112026c1bb004a007401382ff0212372c0364027886e01c2012c025004e011c1d581bb026603a40098437036202740ab82c6804f00740128027008e0eac0b6402787e60402012c2ff037605c4012801d1872003a012c1bb02de04a4021813301d210dc01382108027007417e810d176e01f40868bb701f205ac02b80e9028a0004026863900b2005c0d28437087210ec009805508e617a411880250d420c242e6405589ea13c422c81c2809b043407c834105f62edc0b5805700fa06941ef8437087604fc08a8b9a806b013c6d8803500f20fb40c38c8f17d500ae02a802b125a3d346ae404b82020106092812080732aa45578143155500de1108a78806b00d401c813c80670e4c0f0801b844a1a6a00ac7930017025c39e4007803627340038adb02fe2bba003c01b0416001c00d89cd1b5a3054098804b017e08e43ad4007800e050403440078d46158c46f8e8d0016001c0348c2d035a053c00a81250276231c16184171995008e0c283928037006c0b189cd03222bba00dc01b0046264c33289628047006c46f8413006600dc01180c7022230e46168b7b14be2e24225878a8047237c01b8c15083a106c44382bd00fe013401140338036058c5b14023962628dc5c38b1f1712297c0198bb30cbd006e46f801b13e220940118a07006f247c077841308b1008e01b89ff104a237c0118afb083234744de8c1513b6104c02082bd08b61e3c4d88189011101062098d1d018e30e405340238ba6209446f8c1513b60104222802313620136077841308b5010660a89db006e27fc61c89b10896008a01bc037091a36c40d6802c806f221c4ef882511be30546d882bd13b626c4074846108aa03bc2138a0709f626b432f84250cf20134502401b91be2b3401b801b057a03a422a80ef08260d5a00dc01b091a36c40d64037959a006c09688df130e00dc20980c718720bb201bc98711be03bc20982bd08b60bb200dc12d005a00dc4438b1d083a106c51a8729182a2dfc0088b0f11ea1a143458c130036196c23382ad0436028c5114037825a00b44c388df026600dc074843702bd00de60a8b0f1b92288c20e8c39146a247c52d82ad00e62e02016c729021a06ec15e4029810a04ac661841306ae1ca40868c6c803f0fdc080401581d204ac22a8356801f07cc0a68191025a2b22006caf713aa064456a400995c200240a1817f13e50026501814716c9))) (q (ReplayFast.packedGroup 4 0x405b800300221ca4097800700962d7a002c0050f2500261a2869a800b000c0c0876701861cf4335800f0eb5000e3bf80030e52001400980e9007e1e2c77787050e26000c39480051d3a1e3c5fc801b00121de46e0875e801303bc0018729000a2fe43c7801309c63bbc38886b30e1e1944382871306660024426873f0ed2099c0d38707003e1d7416e8347002e048c0d9800d199602bc18b80d301ca37ec049400d802e003400c8d6e8037000c394800517f23bbc38886b306663a74006837706ea346c71287770ece088c5df87070ee20b7400ccf1900fa0312009c0ef00061ca4002800d06ee032c00c80210c72004c68d808d003a107411e801a8043000c39480050032004c0068eef0e1e194419980090b6a028c39e8b970f16104451184490305007e77787110d661c1438980030e5200141a780a502b61dcc16e884d00461e3a00cc0030e52001477787110d663a741bb87770ee2007c0524009809e026c040400580061ca401d873d0e9a001408f86ac800b07441308c5505ba16dc04a800505be2e5c0898770800b16dc0e88267172e1ddc079876680070ccc77787110d66000c6d586d90e9a1ddc3b388810031000e001878b000a16dc0108b96800b0014452873c800b1dc4777870f0ca20b9400486950f261cf438886b3000a) (q (ReplayFast.packedGroup 2 0x111400a817502960d14075874d017a045c0048edf0672000438281a1000e1c4c3b380dd035d0036005878f0006004439480050c4200543c5803105761dc2005c005000618840058125002a1e2c1a2803105d202dc2dc808b02a9002e0778005000600340c6800a801b000c0088001001a001c020878a801b) (ReplayFast.packedGroup 0 0x3a000c00880050c42002c3c7850d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21095 : (runProg 6 (evenMask 217) (s21095,get4 s21095 0) p21095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u38 := (R (R (R (R (R Z4873 u8 8) u60 60) u72 72) u102 102) u124 124)
  have u62 := (R (R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124) u126 126)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s21095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5840 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1037 84),(R Z6868 u64 64),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1864,Z3043⟩,⟨⟨(R u84 Z183 84),Z6186,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1304 u81 81),(R Z7331 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2217,Z3496⟩,⟨⟨Z505,Z6368,Z505,Z505⟩,⟨(R Z1462 u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2362 109),Z3866⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z6600 u64 64),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1639,(R Z7824 u54 54),Z1639,Z1639⟩,(R u49 Z2588 49),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1117 u54 54),(R Z7004 u54 54),(R Z1117 u54 54),(R Z1117 u54 54)⟩,(R u104 (R u103 Z2012 103) 104),Z3211⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6242,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1345,(R (R Z7417 u16 16) u80 80),Z1345,Z1345⟩,Z2239,Z3585⟩,⟨⟨Z542,Z6428,Z542,Z542⟩,⟨(R u93 Z1495 93),(R Z7623 u54 54),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 (R u103 Z2422 103) 109),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),(R Z6680 u54 54),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1759 u97 97) u102 102),(R (R Z2652 u20 20) u60 60),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6078,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z7191 u16 16) u80 80),Z1148,Z1148⟩,(R u109 Z2128 109),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z347 u72 72),(R (R Z6296 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,(R (R Z7440 u16 16) u80 80),Z1383,Z1383⟩,Z2272,Z3645⟩,⟨⟨Z565,Z6478,Z565,Z565⟩,⟨(R u93 Z1527 93),(R Z7686 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2496 49),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z934 u81 81),(R (R Z6779 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u103 Z1810 103),Z2828,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R Z7282 u64 64),Z1201,Z1201⟩,Z2176,Z3385⟩,⟨⟨Z483,(R (R (R Z6332 u16 16) u54 54) u80 80),Z483,Z483⟩,⟨Z1416,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1416,Z1416⟩,(R u109 Z2314 109),Z3762⟩,⟨⟨Z606,Z6546,Z606,Z606⟩,⟨(R u29 Z1569 29),(R Z7753 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2550 113),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u84 Z1021 84),Z6819,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1848,Z2946,(R (R Z5605 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5968,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1041 84),(R (R Z6877 u54 54) u64 64),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3048 u124 124)⟩,⟨⟨(R u1 Z195 1),Z6196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,(R Z7352 u64 64),Z1316,Z1316⟩,Z2222,Z3503⟩,⟨⟨Z510,Z6386,Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),Z7532,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2385 45),Z3875⟩,⟨⟨(R Z720 u80 80),Z6638,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1650,(R Z7834 u54 54),Z1650,Z1650⟩,(R u113 Z2602 113),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R (R Z7075 u16 16) u80 80),Z1133,Z1133⟩,(R u103 Z2021 103),Z3242⟩,⟨⟨Z300,Z6252,Z300,Z300⟩,⟨Z1354,(R (R Z7424 u16 16) u80 80),Z1354,Z1354⟩,Z2243,Z3613⟩,⟨⟨Z547,Z6440,Z547,Z547⟩,⟨(R u93 Z1499 93),Z7646,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6704,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R (R Z1763 u97 97) u102 102),(R u113 Z2708 113),Z5089⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6092,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z7196 u16 16) u80 80),Z1167,Z1167⟩,Z2151,Z3323⟩,⟨⟨(R u65 Z441 65),(R (R Z6304 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z7446 u16 16) u80 80),Z1396,Z1396⟩,Z2279,Z3672⟩,⟨⟨Z573,Z6500,Z573,Z573⟩,⟨(R u93 Z1532 93),(R Z7704 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6786 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1821,(R u103 Z2833 103),(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z6144,Z139,Z139⟩,⟨(R u56 Z1216 56),(R (R Z7297 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2180,Z3452⟩,⟨⟨Z491,(R (R Z6341 u16 16) u80 80),Z491,Z491⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7471 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2318 109),Z3794⟩,⟨⟨(R Z613 u80 80),Z6560,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z7762 u54 54) u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2554 113),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),(R Z6838 u64 64),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1852,Z2992,(R (R Z5651 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5980,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z232 65),(R Z6216 u54 54),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1325,(R (R Z7402 u16 16) u80 80),Z1325,Z1325⟩,Z2229,Z3531⟩,⟨⟨Z519,Z6404,Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z7551 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2398 45),Z3879⟩,⟨⟨(R Z745 u16 16),(R Z6652 u64 64),(R Z745 u16 16),(R Z745 u16 16)⟩,(R Z1656 u80 80),(R u113 Z2612 113),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1139,Z1139⟩,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z3261⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z6266,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1358,(R (R (R Z7429 u16 16) u54 54) u80 80),Z1358,Z1358⟩,Z2251,Z3618⟩,⟨⟨Z557,Z6456,Z557,Z557⟩,⟨(R u29 Z1503 29),Z7654,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),(R Z6759 u54 54),(R Z908 u17 17),(R Z908 u17 17)⟩,(R (R Z1788 u33 33) u39 39),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6110 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z7200 u16 16) u80 80),Z1191,Z1191⟩,(R Z2159 u46 46),Z3337⟩,⟨⟨Z455,(R (R Z6312 u16 16) u80 80),Z455,Z455⟩,⟨Z1406,(R (R Z7450 u16 16) u80 80),Z1406,Z1406⟩,(R Z2289 u124 124),Z3710⟩,⟨⟨Z580,Z6520,Z580,Z580⟩,⟨(R u29 Z1555 29),(R Z7722 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2522,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u84 Z969 84),(R (R Z6790 u16 16) u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1828,(R (R u56 (R (R Z2866 u40 40) u54 54) 56) u64 64),Z5526⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6154,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1238 84),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2185,Z3460⟩,⟨⟨Z497,(R (R (R Z6348 u16 16) u64 64) u80 80),Z497,Z497⟩,⟨Z1442,(R (R Z7475 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2322 109),Z3823⟩,⟨⟨(R Z617 u80 80),Z6576,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z7778,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2558 113),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1029 84),(R Z6843 u54 54),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u104 Z1856 104),(R Z2996 u124 124),(R (R Z5690 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1091 u81 81),(R (R (R Z6941 u16 16) u54 54) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u104 (R u103 Z2008 103) 104),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u38 Z267 38),Z6228,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1336,(R (R Z7412 u16 16) u80 80),Z1336,Z1336⟩,Z2235,Z3574⟩,⟨⟨Z534,Z6414,Z534,Z534⟩,⟨(R u93 Z1491 93),(R Z7592 u54 54),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2412 109),Z3883⟩,⟨⟨Z750,Z6662,Z750,Z750⟩,(R u38 Z1723 38),(R u113 Z2616 113),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R (R Z7166 u54 54) u64 64),Z1144,Z1144⟩,(R u109 Z2115 109),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z343,Z6278,Z343,Z343⟩,⟨Z1369,(R (R Z7435 u16 16) u80 80),Z1369,Z1369⟩,Z2260,Z3639⟩,⟨⟨Z561,Z6468,Z561,Z561⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z7668 u54 54),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u104 Z2475 104),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u84 Z923 84),Z6766,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1799,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6122,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1197,(R Z7264 u64 64),Z1197,Z1197⟩,Z2170,Z3355⟩,⟨⟨Z472,(R (R Z6324 u16 16) u80 80),Z472,Z472⟩,⟨Z1410,(R (R Z7455 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2302 45),Z3739⟩,⟨⟨Z594,Z6534,Z594,Z594⟩,⟨(R u29 Z1565 29),(R Z7736 u54 54),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2530 49),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u84 Z1017 84),Z6799,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1838,(R u113 Z2933 113),(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z6174 u16 16) u80 80),Z176,Z176⟩,⟨(R u93 Z1286 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2197,Z3488⟩,⟨⟨Z501,Z6360,Z501,Z501⟩,⟨(R u84 Z1450 84),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2326 109),Z3843⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6586,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z7790 u54 54) u64 64),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2578 49),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u84 Z1033 84),(R Z6851 u54 54),(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1860,Z3018,(R (R Z5735 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5851 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1038 84),(R Z6873 u64 64),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1868,Z3044⟩,⟨⟨(R u84 Z187 84),Z6188,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1307,Z7344,Z1307,Z1307⟩,Z2218,Z3498⟩,⟨⟨Z506,Z6376,Z506,Z506⟩,⟨(R u29 Z1468 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2381 u102 102) u126 126),Z3868⟩,⟨⟨(R Z696 u46 46),Z6630,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1641,(R (R Z7826 u54 54) u64 64),Z1641,Z1641⟩,(R u49 Z2589 49),(R (R Z4861 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6008,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u54 54),(R Z7017 u54 54),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u104 (R u103 Z2013 103) 104),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6244,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1347,(R (R Z7421 u16 16) u80 80),Z1347,Z1347⟩,Z2240,Z3589⟩,⟨⟨Z543,(R Z6432 u54 54),Z543,Z543⟩,⟨(R u93 Z1496 93),(R (R Z7626 u54 54) u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 (R u103 Z2423 103) 109),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),Z6692,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1760 u97 97) u102 102),(R u84 Z2664 84),Z5014⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6084 u54 54),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,(R (R Z7192 u16 16) u80 80),Z1154,Z1154⟩,(R Z2133 u97 97),Z3317⟩,⟨⟨(R u1 Z408 1),(R (R Z6298 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,(R (R Z7442 u16 16) u80 80),Z1392,Z1392⟩,Z2273,Z3647⟩,⟨⟨Z567,Z6484,Z567,Z567⟩,⟨(R u93 Z1528 93),(R Z7696 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z936,(R (R Z6782 u16 16) u80 80),Z936,Z936⟩,(R Z1815 u97 97),(R u103 Z2829 103),Z5302⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,(R Z7291 u64 64),Z1203,Z1203⟩,Z2177,Z3417⟩,⟨⟨Z486,(R (R Z6334 u16 16) u80 80),Z486,Z486⟩,⟨Z1419,(R (R Z7468 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2315 109),Z3763⟩,⟨⟨Z607,(R Z6552 u54 54),Z607,Z607⟩,⟨(R u93 Z1580 93),(R Z7754 u54 54),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2551 113),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),Z6822,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u104 Z1849 104),(R u62 Z2965 62),Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5970 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R Z6882 u64 64),Z1042,Z1042⟩,(R u109 Z1917 109),(R Z3049 u124 124)⟩,⟨⟨(R u65 Z221 65),Z6200,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R Z7369 u64 64),Z1321,Z1321⟩,Z2223,Z3505⟩,⟨⟨Z511,Z6392,Z511,Z511⟩,⟨(R u93 Z1484 93),(R Z7534 u54 54),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3876⟩,⟨⟨(R Z721 u80 80),Z6640,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z7845 u54 54) u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2603 113),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z7076 u16 16) u80 80),Z1134,Z1134⟩,(R u103 Z2022 103),Z3244⟩,⟨⟨(R Z321 u8 8),Z6254,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1355,(R (R Z7425 u16 16) u80 80),Z1355,Z1355⟩,Z2244,Z3614⟩,⟨⟨Z548,Z6444,Z548,Z548⟩,⟨Z1500,Z7649,Z1500,Z1500⟩,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R Z6712 u64 64),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,Z1765,(R u113 Z2713 113),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6104,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1175,(R (R (R Z7197 u16 16) u54 54) u80 80),Z1175,Z1175⟩,Z2152,Z3328⟩,⟨⟨(R u65 Z446 65),(R (R Z6306 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z7447 u16 16) u80 80),Z1401,Z1401⟩,Z2281,Z3675⟩,⟨⟨Z574,Z6508,Z574,Z574⟩,⟨(R u93 Z1534 93),(R Z7713 u54 54),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6787 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1822,(R Z2835 u120 120),(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z6146,Z141,Z141⟩,⟨(R u84 Z1228 84),(R (R Z7298 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2182,Z3455⟩,⟨⟨Z492,(R (R Z6342 u16 16) u80 80),Z492,Z492⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z7472 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2319 109),Z3797⟩,⟨⟨(R Z614 u80 80),Z6564,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),(R Z7767 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u84 Z1026 84),Z6839,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1853,(R (R Z2993 u124 124) u126 126),(R (R Z5660 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5982,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u104 (R u103 Z2004 103) 104),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z244,Z6218,Z244,Z244⟩,⟨Z1327,(R (R Z7404 u16 16) u80 80),Z1327,Z1327⟩,Z2230,Z3533⟩,⟨⟨Z522,Z6408,Z522,Z522⟩,⟨(R u93 Z1488 93),(R Z7552 u54 54),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2409 109),Z3880⟩,⟨⟨(R Z746 u16 16),(R Z6656 u54 54),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1657 u80 80),(R u113 Z2613 113),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6042 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z7132 u54 54),Z1140,Z1140⟩,Z2083,Z3263⟩,⟨⟨Z340,Z6268,Z340,Z340⟩,⟨Z1359,(R (R Z7432 u16 16) u80 80),Z1359,Z1359⟩,Z2253,Z3619⟩,⟨⟨Z558,Z6458,Z558,Z558⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z7655 u54 54),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u104 Z2466 104),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),(R Z6763 u64 64),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1789 u33 33),(R (R Z2782 u120 120) u126 126),Z5150⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6114,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1193,Z1193⟩,(R Z2161 u46 46),Z3339⟩,⟨⟨Z459,(R (R Z6314 u16 16) u80 80),Z459,Z459⟩,⟨Z1407,(R (R Z7451 u16 16) u80 80),Z1407,Z1407⟩,(R Z2291 u124 124),Z3725⟩,⟨⟨Z581,Z6524,Z581,Z581⟩,⟨(R u29 Z1556 29),(R Z7731 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2524 49),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u84 Z972 84),(R (R Z6791 u16 16) u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1832,(R u49 Z2895 49),(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z6156,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7303 u16 16) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2186,Z3462⟩,⟨⟨Z498,Z6352,Z498,Z498⟩,⟨(R u84 Z1444 84),(R (R Z7476 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2323 109),Z3827⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6578,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z7780,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2575,(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R u84 Z1030 84),(R Z6847 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u104 Z1857 104),(R Z2997 u126 126),(R (R Z5695 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z6944 u16 16) u80 80),Z1095,Z1095⟩,(R u104 (R u103 Z2009 103) 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z281,(R (R Z6236 u16 16) u80 80),Z281,Z281⟩,⟨Z1337,(R (R Z7413 u16 16) u80 80),Z1337,Z1337⟩,Z2236,Z3575⟩,⟨⟨Z536,Z6416,Z536,Z536⟩,⟨(R u93 Z1492 93),Z7598,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3885⟩,⟨⟨Z767,Z6666,Z767,Z767⟩,(R Z1736 u33 33),(R u113 Z2617 113),Z4981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6054,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z7173 u16 16) u80 80),Z1145,Z1145⟩,(R u109 Z2116 109),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u103 Z344 103),Z6280,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,(R (R Z7437 u16 16) u80 80),Z1370,Z1370⟩,(R Z2266 u60 60),Z3641⟩,⟨⟨Z562,Z6470,Z562,Z562⟩,⟨(R u29 Z1508 29),(R Z7672 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u104 Z2478 104),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u84 Z924 84),Z6770,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1800,Z2787,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1198,(R Z7273 u54 54),Z1198,Z1198⟩,Z2171,Z3357⟩,⟨⟨Z475,(R (R Z6326 u16 16) u80 80),Z475,Z475⟩,⟨Z1411,(R (R (R Z7456 u16 16) u54 54) u80 80),Z1411,Z1411⟩,(R u45 Z2306 45),Z3756⟩,⟨⟨Z595,Z6536,Z595,Z595⟩,⟨(R u29 Z1566 29),(R Z7740 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2531 49),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1018 84),(R Z6801 u54 54),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u104 Z1845 104),(R u113 Z2934 113),(R (R Z5585 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z6176 u16 16) u80 80),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1287 93),Z7309,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2198,Z3489⟩,⟨⟨Z502,Z6362,Z502,Z502⟩,⟨Z1451,(R (R (R Z7481 u16 16) u54 54) u80 80),Z1451,Z1451⟩,(R u109 Z2328 109),Z3847⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6588,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1628 u64 64),(R Z7818 u54 54),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2579 49),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u84 Z1034 84),(R Z6855 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u104 Z1861 104),Z3037,(R (R Z5751 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5960,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1039 84),(R Z6874 u54 54),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1871,(R Z3046 u124 124)⟩,⟨⟨(R Z189 u72 72),Z6192,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1309,Z7346,Z1309,Z1309⟩,Z2219,Z3500⟩,⟨⟨Z508,Z6378,Z508,Z508⟩,⟨(R u29 Z1473 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2382,Z3873⟩,⟨⟨(R Z718 u80 80),Z6632,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1643,(R Z7831 u64 64),Z1643,Z1643⟩,(R u49 Z2590 49),(R (R Z4862 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6012 u54 54),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R (R Z7071 u16 16) u80 80),Z1124,Z1124⟩,(R u103 Z2015 103),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z298 u102 102),Z6246,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1348,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1348,Z1348⟩,Z2241,Z3591⟩,⟨⟨Z544,Z6434,Z544,Z544⟩,⟨(R u93 Z1497 93),Z7643,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2424 109),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z776,Z6696,Z776,Z776⟩,(R (R Z1761 u97 97) u102 102),(R u84 Z2670 84),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6086,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R (R Z7193 u16 16) u80 80),Z1155,Z1155⟩,Z2136,Z3318⟩,⟨⟨(R u65 Z434 65),(R (R Z6300 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1394,Z1394⟩,Z2275,Z3649⟩,⟨⟨Z568,Z6488,Z568,Z568⟩,⟨(R u93 Z1529 93),Z7698,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2507 113),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6783 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1818,(R u103 Z2830 103),(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1205 56),(R (R Z7293 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2178,Z3422⟩,⟨⟨Z488,(R (R Z6336 u16 16) u80 80),Z488,Z488⟩,⟨Z1425,(R (R (R Z7469 u16 16) u54 54) u80 80),Z1425,Z1425⟩,(R u109 Z2316 109),Z3764⟩,⟨⟨Z611,Z6554,Z611,Z611⟩,⟨(R u93 Z1581 93),(R Z7758 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2552 113),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),Z6823,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u104 Z1850 104),(R Z2970 u60 60),(R (R Z5614 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5972 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z3050 u124 124)⟩,⟨⟨(R u65 Z226 65),Z6208,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R Z7382 u64 64),Z1322,Z1322⟩,Z2224,Z3506⟩,⟨⟨Z512,Z6396,Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z7538 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2394 45),Z3877⟩,⟨⟨Z722,Z6644,Z722,Z722⟩,⟨Z1654,(R (R Z7847 u54 54) u64 64),Z1654,Z1654⟩,(R u113 Z2604 113),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6028 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,(R (R (R Z7077 u16 16) u54 54) u80 80),Z1135,Z1135⟩,(R u103 Z2029 103),Z3258⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6256,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1356,(R (R Z7427 u16 16) u80 80),Z1356,Z1356⟩,Z2246,Z3615⟩,⟨⟨Z551,Z6452,Z551,Z551⟩,⟨(R u29 Z1501 29),(R Z7651 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6743 u54 54),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R (R Z1786 u33 33) u39 39),(R u113 Z2720 113),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6106,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1179,(R (R Z7198 u16 16) u80 80),Z1179,Z1179⟩,Z2156,Z3331⟩,⟨⟨(R u65 Z447 65),(R (R Z6308 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R (R Z7448 u16 16) u54 54) u80 80),Z1402,Z1402⟩,Z2283,Z3677⟩,⟨⟨Z575,Z6512,Z575,Z575⟩,⟨Z1553,Z7716,Z1553,Z1553⟩,(R u113 Z2515 113),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z967 84),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1826,(R u56 Z2847 56),(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6148,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1229,(R (R Z7300 u16 16) u80 80),Z1229,Z1229⟩,Z2183,Z3456⟩,⟨⟨Z495,(R (R Z6344 u16 16) u80 80),Z495,Z495⟩,⟨Z1440,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1440,Z1440⟩,(R u109 Z2320 109),Z3799⟩,⟨⟨Z615,(R Z6568 u64 64),Z615,Z615⟩,⟨(R u93 Z1591 93),Z7776,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2556 113),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),Z6841,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1854,(R (R Z2994 u124 124) u126 126),Z5666⟩⟩⟩,⟨⟨⟨⟨Z35,Z5984,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u104 (R u103 Z2006 103) 104),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z247,Z6220,Z247,Z247⟩,⟨Z1330,(R (R Z7409 u16 16) u80 80),Z1330,Z1330⟩,Z2231,Z3566⟩,⟨⟨Z524,Z6410,Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R Z7560 u54 54) u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3881⟩,⟨⟨(R Z747 u16 16),Z6658,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1658 u80 80),(R u113 Z2614 113),Z4911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R Z7153 u54 54),Z1142,Z1142⟩,(R u45 Z2084 45),Z3300⟩,⟨⟨(R u103 Z341 103),Z6270,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1360,Z1360⟩,Z2255,Z3620⟩,⟨⟨Z559,Z6460,Z559,Z559⟩,⟨(R u29 Z1505 29),Z7657,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u104 Z2469 104),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u84 Z921 84),(R (R Z6764 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,(R (R Z1791 u33 33) u39 39),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6118,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,(R Z7247 u64 64),Z1195,Z1195⟩,Z2164,Z3351⟩,⟨⟨Z465,(R (R Z6316 u16 16) u80 80),Z465,Z465⟩,⟨Z1408,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R Z2292 u124 124),Z3729⟩,⟨⟨Z585,Z6528,Z585,Z585⟩,⟨(R u29 Z1557 29),Z7734,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2525 49),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1833,(R u113 Z2921 113),(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z6160,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2188,Z3465⟩,⟨⟨Z499,Z6354,Z499,Z499⟩,⟨Z1445,(R (R Z7477 u16 16) u80 80),Z1445,Z1445⟩,(R u109 Z2324 109),Z3829⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6580,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R Z7781 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2576 49),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z6849,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1858,(R (R Z2998 u124 124) u126 126),Z5697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5994,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1101,Z1101⟩,(R u104 (R u103 Z2010 103) 104),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z290,Z6238,Z290,Z290⟩,⟨Z1341,(R (R Z7414 u16 16) u80 80),Z1341,Z1341⟩,Z2237,Z3581⟩,⟨⟨Z539,Z6424,Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z7613 u54 54),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2420 109),Z3886⟩,⟨⟨(R Z771 u80 80),Z6668,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1753,Z2626,(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,Z6062,Z87,Z87⟩,⟨Z1146,(R (R Z7188 u16 16) u80 80),Z1146,Z1146⟩,(R u109 Z2121 109),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u103 Z345 103),Z6288,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,(R (R Z7438 u16 16) u80 80),Z1380,Z1380⟩,Z2269,Z3642⟩,⟨⟨Z563,Z6472,Z563,Z563⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z7677 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2484 u80 80),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨Z926,(R Z6774 u54 54),Z926,Z926⟩,(R u103 Z1808 103),(R u56 Z2796 56),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6128,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R Z7277 u64 64),Z1199,Z1199⟩,Z2173,Z3359⟩,⟨⟨Z476,(R (R Z6328 u16 16) u80 80),Z476,Z476⟩,⟨Z1413,(R (R Z7458 u16 16) u80 80),Z1413,Z1413⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3758⟩,⟨⟨Z600,Z6542,Z600,Z600⟩,⟨(R u29 Z1567 29),Z7748,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2532 49),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u84 Z1019 84),Z6809,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1846,(R u113 Z2939 113),Z5588⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6180,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1292 93),Z7313,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2199,Z3493⟩,⟨⟨Z503,Z6364,Z503,Z503⟩,⟨(R u84 Z1453 84),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2356 109),Z3854⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6592,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7822 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2586 49),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u84 Z1035 84),Z6863,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u104 Z1862 104),Z3038,(R (R Z5776 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5964,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1040 84),(R Z6875 u54 54),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3047 u124 124)⟩,⟨⟨Z194,Z6194,Z194,Z194⟩,⟨Z1311,Z7351,Z1311,Z1311⟩,Z2220,Z3501⟩,⟨⟨Z509,(R Z6384 u54 54),Z509,Z509⟩,⟨(R u29 Z1474 29),Z7515,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2383 45),Z3874⟩,⟨⟨(R Z719 u80 80),(R Z6636 u54 54),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1645,(R Z7833 u54 54),Z1645,Z1645⟩,(R u49 Z2591 49),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z7072 u16 16) u80 80),Z1128,Z1128⟩,(R u103 Z2016 103),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z6248,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1353,(R (R Z7423 u16 16) u80 80),Z1353,Z1353⟩,Z2242,Z3596⟩,⟨⟨Z545,Z6436,Z545,Z545⟩,⟨(R u93 Z1498 93),Z7645,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2435,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z883,(R Z6700 u64 64),Z883,Z883⟩,(R Z1762 u97 97),(R (R Z2675 u120 120) u124 124),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,(R (R Z7195 u16 16) u80 80),Z1158,Z1158⟩,Z2150,Z3321⟩,⟨⟨(R u65 Z440 65),(R (R Z6302 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z7444 u16 16) u80 80),Z1395,Z1395⟩,Z2277,Z3651⟩,⟨⟨Z569,Z6496,Z569,Z569⟩,⟨(R u93 Z1531 93),Z7703,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2508 113),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z6784 u16 16) u80 80),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1820,(R u103 Z2832 103),(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1210 56),(R (R Z7296 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2179,Z3427⟩,⟨⟨Z489,(R (R Z6340 u16 16) u80 80),Z489,Z489⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7470 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2317 109),Z3793⟩,⟨⟨(R Z612 u80 80),Z6556,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),(R Z7760 u54 54),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2553 113),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1024 84),Z6826,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u104 Z1851 104),Z2982,(R (R Z5635 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5976,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z6912 u54 54),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R u38 Z1946 38) u40 40) u46 46),Z3051⟩,⟨⟨(R u65 Z227 65),Z6210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z7400 u16 16) u80 80),Z1323,Z1323⟩,Z2225,Z3527⟩,⟨⟨Z518,Z6402,Z518,Z518⟩,⟨(R u93 Z1486 93),(R Z7547 u54 54),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3878⟩,⟨⟨Z724,Z6648,Z724,Z724⟩,(R Z1655 u80 80),(R u113 Z2605 113),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,(R (R Z7080 u16 16) u80 80),Z1137,Z1137⟩,(R u104 (R u103 Z2061 103) 104),Z3260⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z6260,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1357,(R (R Z7428 u16 16) u80 80),Z1357,Z1357⟩,Z2249,Z3616⟩,⟨⟨Z556,Z6454,Z556,Z556⟩,⟨(R u29 Z1502 29),Z7653,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z6749 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R (R Z1787 u33 33) u39 39),Z2731,Z5117⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6108,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R (R Z7199 u16 16) u80 80),Z1181,Z1181⟩,(R Z2158 u46 46),Z3335⟩,⟨⟨(R u65 Z452 65),(R (R Z6310 u16 16) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z7449 u16 16) u80 80),Z1404,Z1404⟩,Z2286,Z3708⟩,⟨⟨Z579,(R Z6516 u54 54),Z579,Z579⟩,⟨(R u29 Z1554 29),(R Z7717 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u84 Z968 84),(R (R Z6789 u16 16) u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1827,(R (R u56 (R (R Z2864 u40 40) u54 54) 56) u64 64),Z5522⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z6152 u54 54),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1232 84),(R (R Z7301 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2184,Z3458⟩,⟨⟨Z496,(R (R (R Z6346 u16 16) u64 64) u80 80),Z496,Z496⟩,⟨(R u84 Z1441 84),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2321 109),Z3800⟩,⟨⟨(R Z616 u80 80),Z6574,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1592 93),(R Z7777 u54 54),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2557 113),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u84 Z1028 84),Z6842,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u104 Z1855 104),(R (R Z2995 u124 124) u126 126),(R (R Z5669 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5988,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u104 (R u103 Z2007 103) 104),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u38 Z265 38),Z6224,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1335,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1335,Z1335⟩,Z2232,Z3572⟩,⟨⟨Z531,Z6412,Z531,Z531⟩,⟨(R u93 Z1490 93),Z7575,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2411 109),Z3882⟩,⟨⟨(R Z748 u16 16),Z6660,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1712,(R u113 Z2615 113),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6050,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R Z7158 u54 54),Z1143,Z1143⟩,(R u109 Z2110 109),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R u103 Z342 103),Z6272,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,(R (R Z7434 u16 16) u80 80),Z1368,Z1368⟩,Z2257,Z3633⟩,⟨⟨Z560,Z6466,Z560,Z560⟩,⟨(R u29 Z1506 29),Z7667,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u104 Z2472 104),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u84 Z922 84),Z6765,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u103 Z1796 103),(R (R Z2785 u102 102) u126 126),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6120,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1196,Z7258,Z1196,Z1196⟩,Z2166,Z3352⟩,⟨⟨Z471,(R (R Z6322 u16 16) u80 80),Z471,Z471⟩,⟨Z1409,(R (R Z7454 u16 16) u80 80),Z1409,Z1409⟩,(R Z2294 u124 124),Z3733⟩,⟨⟨Z593,(R Z6532 u64 64),Z593,Z593⟩,⟨(R u29 Z1564 29),Z7735,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2526 49),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),Z6795,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1834,(R u113 Z2928 113),(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6164,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1281 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2189,Z3467⟩,⟨⟨Z500,Z6358,Z500,Z500⟩,⟨(R u84 Z1447 84),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2325 109),Z3830⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6584 u54 54),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z7786 u64 64),Z1606,Z1606⟩,(R u49 Z2577 49),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1032 84),Z6850,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1859,Z2999,(R (R Z5714 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R Z6987 u54 54),Z1107,Z1107⟩,(R u104 (R u103 Z2011 103) 104),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6240,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1343,(R (R Z7416 u16 16) u80 80),Z1343,Z1343⟩,Z2238,Z3582⟩,⟨⟨Z541,Z6426,Z541,Z541⟩,⟨(R u93 Z1494 93),(R Z7618 u54 54),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2421 109),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),(R Z6676 u54 54),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1758,Z2628,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z6066,Z88,Z88⟩,⟨Z1147,(R (R Z7189 u16 16) u80 80),Z1147,Z1147⟩,(R u109 Z2122 109),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z6294 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1382,(R (R (R Z7439 u16 16) u54 54) u80 80),Z1382,Z1382⟩,Z2270,Z3644⟩,⟨⟨Z564,(R Z6476 u54 54),Z564,Z564⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7681 u54 54) u64 64),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2490 49),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z927,(R Z6778 u64 64),Z927,Z927⟩,(R u103 Z1809 103),(R u103 Z2827 103),(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R Z7278 u54 54),Z1200,Z1200⟩,Z2175,Z3382⟩,⟨⟨Z478,(R (R (R Z6330 u16 16) u54 54) u80 80),Z478,Z478⟩,⟨Z1414,(R (R Z7459 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2313 109),Z3759⟩,⟨⟨Z601,Z6544,Z601,Z601⟩,⟨(R u29 Z1568 29),(R Z7749 u54 54),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2549 113),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u84 Z1020 84),(R Z6813 u54 54),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1847,Z2942,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,Z6184,Z182,Z182⟩,⟨(R u93 Z1293 93),Z7323,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3495⟩,⟨⟨Z504,Z6366,Z504,Z504⟩,⟨(R u84 Z1456 84),(R (R Z7484 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2359 109),Z3861⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6596,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7823 u54 54),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2587 49),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1036 84),(R Z6864 u54 54),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u104 Z1863 104),Z3042,(R (R Z5787 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21095 ok21095)
