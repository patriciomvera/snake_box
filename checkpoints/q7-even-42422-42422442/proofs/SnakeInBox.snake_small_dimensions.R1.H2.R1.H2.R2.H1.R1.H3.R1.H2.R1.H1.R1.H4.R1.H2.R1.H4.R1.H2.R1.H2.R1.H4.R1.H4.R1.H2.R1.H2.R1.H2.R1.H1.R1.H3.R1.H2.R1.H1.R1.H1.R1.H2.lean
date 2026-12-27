import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552508028) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 8855247889082935050268) (lf 101716168319113) (lf 101716168319113)) (node (lf 130856783495310) (lf 10403102742) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 9076897071433748742214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 783720904101576748) (lf 92918464454789) (lf 92918464454789)) (node (lf 12282405043) (lf 819749701456150572) (lf 12282405043) (lf 12282405043)) (node (lf 123709622493385) (lf 17180917787) (lf 123709622493385) (lf 123709622493385)) (lf 114852675792889672658419804)) (node (node (lf 79724123619464) (lf 963886881576763476) (lf 79724123619464) (lf 79724123619464)) (node (lf 94905178124558540946620442) (lf 100067235512366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826975) (lf 90169483231246) (lf 1826975) (lf 1826975)) (lf 3522845)) (node (node (lf 1302683) (lf 954857688666898476) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 139651667968076) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 8781695104366632828964) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 872488965) (lf 918841536836894748) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 8855401011470265925660) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262711230546) (lf 1071946881670430756) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279994892218925104) (lf 9003074085033454960744) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 954873083440300104) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 138004682096720) (lf 1810587) (lf 1810587)) (lf 141304358887647)) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 9297978767246163886132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652184) (lf 9932767252) (lf 140752589652184) (lf 140752589652184)) (lf 3391789)) (node (node (lf 999903581552459926) (lf 12214992950) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745223) (lf 138553498501216) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 118753162035248) (lf 132506789159081) (lf 132506789159081)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 878297595452440606) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 9297942726354516951070) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 138001997414448) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 112710479093893) (lf 1144013269854871604) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 1144046258022760560) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 91268592222216) (lf 6241820749) (lf 6241820749)) (lf 141304224686305)) (node (node (lf 14429642899) (lf 1144052856904466556) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 108861718052886) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 1144030863249358932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296258696) (lf 1130538755527983112) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930605) (lf 12348686392) (lf 68727060930605) (lf 68727060930605)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 116558836432926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 1269840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13798700558169410289718)) (node (node (lf 9731956875) (lf 13423108168) (lf 9731956875) (lf 9731956875)) (node (lf 171527639580724) (lf 8855355984270085161004) (lf 171527639580724) (lf 171527639580724)) (node (lf 9298167940976408625308) (lf 101164465455116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178761)) (node (node (lf 12416376969) (lf 954849992085504030) (lf 12416376969) (lf 12416376969)) (node (lf 12819226783) (lf 8855446071655795523656) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 3490125)) (node (node (lf 10847144912192639614982) (lf 8855148809891132719132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129757137707210) (lf 9530466318) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298226494919463764140) (lf 16375513168) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 98965710725172)))) (node (node (node (node (lf 1204357) (lf 878288799225069596) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 7527091322972686172188) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 1130533258909286422) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1108013059601662032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 110512261111941) (lf 900814488306475052) (lf 110512261111941) (lf 110512261111941)) (node (lf 1482805) (lf 11544100908) (lf 1482805) (lf 1482805)) (node (lf 1008925627905638600) (lf 138001997496390) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304224719085)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 112161863598126) (lf 1548443) (lf 1548443)) (node (lf 6510338129) (lf 8781388847497343172622) (lf 6510338129) (lf 6510338129)) (lf 3277089)) (node (node (lf 1946329101) (lf 1135001673762045996) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504384708614) (lf 9298167936022699835476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 118758396592166) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 1080971123422527516) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 9298239962830412316700) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771155) (lf 91269867372582) (lf 134704738771155) (lf 134704738771155)) (lf 141303419347177)) (node (node (lf 86321394720907) (lf 1080959575597105187) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025301) (lf 13423149128) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971)) (lf 9445881521099197104318)) (node (node (lf 12147925125) (lf 1144037463741677664) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 8855355988668131672116) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 1098959680724140052) (lf 843843) (lf 843843)) (lf 3457327)) (node (node (lf 19328139292) (lf 963880281084444744) (lf 19328139292) (lf 19328139292)) (node (lf 48933703852041) (lf 9372081028500401651824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 135247849717808) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393))) (node (node (node (lf 4764852231) (lf 900806791725080606) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103366625961301253300994070) (lf 138003205521456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664461525)) (node (node (lf 7526974222789667537028) (lf 954863182198366262) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957911) (lf 7379481350381815316524) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165)) (lf 1157564759124345056)) (node (node (lf 12282159239) (lf 900805697045331996) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 8560181045397803286550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 99517145063557) (lf 1080987065535823968) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 10403020812) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 13288210502) (lf 132507057823917) (lf 132507057823917)) (lf 3383707))) (node (node (node (lf 145136138895364) (lf 1144021518340046878) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 15570526312) (lf 1777753) (lf 1777753)) (lf 1144050111280365782)) (node (node (lf 96217938927759) (lf 1144024264971190339) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 117659287601196) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 127552744914956) (lf 6510338079) (lf 6510338079)) (lf 3293449)) (node (node (lf 14563844233) (lf 1134993977180651550) (lf 14563844233) (lf 14563844233)) (node (lf 17248526521) (lf 138551887888456) (lf 17248526521) (lf 17248526521)) (node (lf 7047274567) (lf 8560118002699601379364) (lf 7047274567) (lf 7047274567)) (lf 3391829)) (node (node (lf 100617059360903) (lf 1080956280015552540) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 129756868477016) (lf 69826572574767) (lf 69826572574767)) (lf 112159850332227)))) (node (node (node (node (lf 1204359) (lf 783715955829489692) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 7896125283639350624284) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 1153051255569743952) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13490266249) (lf 954857684640227372) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864341) (lf 1080959579355742254) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 1130533262130511942) (lf 778323) (lf 778323)) (lf 9445872513899808129212)) (node (node (lf 14161207443) (lf 1080981565829988419) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 106390194929471084095537232) (lf 129751902421006) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309861)) (node (node (lf 990895282651873428) (lf 954858788178526254) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118210990497927) (lf 139652204838996) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 9076897053841562697766) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342691))) (node (node (node (lf 11074084997) (lf 1134992876326379548) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 900812295054622750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771093) (lf 891803996086911014) (lf 134704738771093) (lf 134704738771093)) (lf 140753663541480)) (node (node (lf 112710479093899) (lf 900827139937992756) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 1144026466813460556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 1130534364192292972) (lf 2056395) (lf 2056395)) (lf 70927023841377)) (node (node (lf 1237015) (lf 1135039060579942512) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 116560312827956) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 6789140491931134230550) (lf 1925349) (lf 1925349)) (lf 3309873)) (node (node (lf 1368227) (lf 954875280852942924) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 1130485978969063432) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 1099005860212703280) (lf 16040960235) (lf 16040960235)) (lf 3277175))) (node (node (node (lf 9597689991) (lf 954849988058832926) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 7527172388865490616350) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748119) (lf 138004682096688) (lf 119311441748119) (lf 119311441748119)) (lf 1135041812513849524)) (node (node (lf 7527046286980976582788) (lf 1135007169977540662) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 129751499767816) (lf 16980386013) (lf 16980386013)) (lf 3219847)) (node (node (lf 118208171532435) (lf 10470162460) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 123157516910646) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 6789149506826970382372) (lf 7047258149) (lf 7047258149)) (lf 3260743)) (node (node (lf 6641602578041397330052) (lf 1144046256412147824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162573) (lf 85221547048972) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 130855172161606) (lf 139104127590605) (lf 139104127590605)) (lf 3506559))) (node (node (node (lf 145140366778372) (lf 109964250382408) (lf 145140366778372) (lf 145140366778372)) (node (lf 1071961176664260750) (lf 9298167906335885885470) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287332425) (lf 15973179502) (lf 53332287332425) (lf 53332287332425)) (lf 1144050110474928310)) (node (node (lf 11745222795) (lf 963882476215304259) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 131952938975276) (lf 12416639145) (lf 12416639145)) (node (lf 15101321431) (lf 972854491232206860) (lf 15101321431) (lf 15101321431)) (lf 3211535)) (node (node (lf 118757323341960) (lf 98967321968692) (lf 118757323341960) (lf 118757323341960)) (node (lf 17181425852) (lf 9298113888429124780108) (lf 17181425852) (lf 17181425852)) (node (lf 7986798663) (lf 11006509092) (lf 7986798663) (lf 7986798663)) (lf 3408215)) (node (node (lf 8486322021408760414342) (lf 7527055294175667142684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040681615) (lf 1107970730014720014) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 129757942218856) (lf 132507192058031) (lf 132507192058031)) (lf 117660831580246)))) (node (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 7181017131) (lf 9371864809538799108124) (lf 7181017131) (lf 7181017131)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 9076843038133824847960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 900819992307105846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827037) (lf 127553751547984) (lf 1827037) (lf 1827037)) (lf 115457138711704186634616894)) (node (node (lf 29139004465171) (lf 1144031961552699459) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 123709958095064) (lf 90169885884436) (lf 123709958095064) (lf 123709958095064)) (lf 3260711)) (node (node (lf 2080563215) (lf 954862086713409588) (lf 2080563215) (lf 2080563215)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 15570108464) (lf 132506789404873) (lf 132506789404873)) (lf 3260777))) (node (node (node (lf 738671712145571973) (lf 92369916772382) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364884) (lf 1071947981182058534) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443662547)) (node (node (lf 95118293082253) (lf 1080971125033140276) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 14362673238) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 6124994647185017716744) (lf 6510321749) (lf 6510321749)) (lf 17249067261)) (node (node (lf 10256632915856606773254) (lf 16913031292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 8560027923010472411158) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 29140078338053) (lf 1135019265948090444) (lf 29140078338053) (lf 29140078338053)) (node (lf 127557845983430) (lf 1130512367248523272) (lf 127557845983430) (lf 127557845983430)) (node (lf 9224444023324234301610) (lf 1153051255569743920) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 1008893184392585246) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 112160789856286) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116164807) (lf 1071957876786708536) (lf 135804116164807) (lf 135804116164807)) (lf 69826975260727)) (node (node (lf 1215997189164187654) (lf 954873085252239432) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076626847213796245654) (lf 7527172396562072010796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 140746616209416) (lf 14832803997) (lf 14832803997)) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 783713206245113886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2089151) (lf 112163608428616) (lf 2089151) (lf 2089151)) (node (lf 16443580645) (lf 8560036937906308562980) (lf 16443580645) (lf 16443580645)) (lf 3375437)) (node (node (lf 8412526040113556504708) (lf 6641539521041959993372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 698140415144149006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 14496235600) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 86871082819614))) (node (node (node (lf 11342520455) (lf 131954482937968) (lf 11342520455) (lf 11342520455)) (node (lf 167133284016174) (lf 138549069316126) (lf 167133284016174) (lf 167133284016174)) (node (lf 14564384981) (lf 16846323828) (lf 14564384981) (lf 14564384981)) (lf 2089211)) (node (node (lf 6420178585566483398790) (lf 13691805772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515689) (lf 9372080991117006307372) (lf 1515689) (lf 1515689)) (node (lf 1827031) (lf 6051207674188580175886) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 1269787) (lf 131952670802032) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 9298167931624653324364) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 8560181053094384680996) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 128104447402149) (lf 7379508363183486566428) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783528134) (lf 1071941933398343700) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 135255768875116) (lf 16040911023) (lf 16040911023)) (lf 131954482741360))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139647641436227) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 98966515908636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071978770662473870) (lf 16845553686) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 1062977062656868432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 110510650499205) (lf 878300894926897196) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170899) (lf 900814494748966956) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 17181139072) (lf 15101272277) (lf 15101272277)) (lf 114852675792889672658288700)) (node (node (lf 9731948684) (lf 1008922871206674499) (lf 9731948684) (lf 9731948684)) (node (lf 1564861) (lf 9297978763947629002798) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 7305649321597894688782) (lf 17114587295) (lf 17114587295)) (lf 3359007)) (node (node (lf 1269907) (lf 1008900884195442732) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 9372081008709192351820) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 91264834207782) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 963856087936163868) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 117658213859356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544200349672429731860) (lf 1130534359360454692) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192107241) (lf 9445795942803289505896) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 963880282695057480) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 135250333057104) (lf 1827027) (lf 1827027)) (lf 141304358887615)) (node (node (lf 10537312389) (lf 1135030259721961539) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 129752305074196) (lf 843877) (lf 843877)) (lf 3457325)) (node (node (lf 999903581552459918) (lf 1135007171320184886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964745) (lf 139653010145376) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 127550328799280) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342703))) (node (node (node (lf 4764803079) (lf 810734798842003486) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674276) (lf 7379508364282998194206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 10402529328) (lf 65426915254295) (lf 65426915254295)) (lf 9224480056519836713138)) (node (node (lf 112711552835717) (lf 900819985864613942) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 16912810108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 7305658325498614562824) (lf 8389369941) (lf 8389369941)) (lf 17249050865)) (node (node (lf 10671546503) (lf 711654512695427100) (lf 10671546503) (lf 10671546503)) (node (lf 16980091037) (lf 139650057355316) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 10066984982) (lf 1925315) (lf 1925315)) (lf 3473723)) (node (node (lf 99517413531813) (lf 1080981567977685078) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557845983368) (lf 698136016963354636) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129722466349) (lf 1071957873766563896) (lf 62129722466349) (lf 62129722466349)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1134993975838007326) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 9298113863140357341214) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076770979996205891734) (lf 2056272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310421719)) (node (node (lf 87420906365063) (lf 13422362691) (lf 87420906365063) (lf 87420906365063)) (node (lf 171527639580724) (lf 112161729380396) (lf 171527639580724) (lf 171527639580724)) (node (lf 1826911) (lf 828739302619283468) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 14563860617) (lf 963857191340261406) (lf 14563860617) (lf 14563860617)) (node (lf 17114325167) (lf 123158724870216) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 100617059377319) (lf 86871887822876) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960038027404) (lf 16845488142) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007367613317292) (lf 16509747280) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 107214598701110)))) (node (node (node (node (lf 1335429) (lf 107213659275292) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 100066027552796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 1071941933532561430) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202545) (lf 1153049056546455632) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11342585993) (lf 900827139401121836) (lf 11342585993) (lf 11342585993)) (node (lf 29140480991253) (lf 1135001675372658732) (lf 29140480991253) (lf 29140480991253)) (node (lf 778333) (lf 972886381565771846) (lf 778333) (lf 778333)) (lf 141304224653501)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 116559910174766) (lf 2056381) (lf 2056381)) (node (lf 6510288977) (lf 9002749776382260445198) (lf 6510288977) (lf 6510288977)) (lf 3293473)) (node (node (lf 85837127663780156267462668) (lf 1144008873016803372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430052551) (lf 131955623329876) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 134151559610406) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 138548935098396) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 137999849750566) (lf 119311307530389) (lf 119311307530389)) (lf 1153054011731837160)) (node (node (lf 95117487743115) (lf 1080959575597277230) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 1135017068535447624) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054)) (node (node (lf 14295408773) (lf 16107044931) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 112162266251316) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 9076897043945958047764) (lf 843811) (lf 843811)) (lf 3178801)) (node (node (lf 303139) (lf 1008916277358231624) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 139654889193596) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 140746078945328) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 900827138461597726) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 127553751547952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664330421)) (node (node (lf 7527046280383705464964) (lf 1008906378532118582) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 7895990184446622285868) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 9127460872) (lf 8389369885) (lf 8389369885)) (lf 3162371)) (node (node (lf 14429642887) (lf 918820095554846748) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 112162400469046) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1107967979624726550) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 125906229469349) (lf 15033565280) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925323) (lf 16845471756) (lf 1925323) (lf 1925323)) (node (lf 139104396091597) (lf 118760544075846) (lf 139104396091597) (lf 139104396091597)) (lf 3408255))) (node (node (node (lf 1188989884648439812) (lf 94569275613228) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 9298122870339612098590) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 16846225512) (lf 53332287348821) (lf 53332287348821)) (lf 1144050111280365750)) (node (node (lf 10671497359) (lf 1144024269602144328) (lf 10671497359) (lf 10671497359)) (node (lf 12416639157) (lf 8855446056262632734764) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 129751768203276) (lf 8523604055) (lf 8523604055)) (lf 3326217)) (node (node (lf 14564139157) (lf 1144001176435408926) (lf 14564139157) (lf 14564139157)) (node (lf 12752224440) (lf 139651399532616) (lf 12752224440) (lf 12752224440)) (node (lf 7047274535) (lf 8781478931584518651940) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 6715398561535624495238) (lf 11275567132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137707148) (lf 1071941932995690510) (lf 129757137707148) (lf 129757137707148)) (node (lf 13503521126143666995246) (lf 130856380121176) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 112163273441356)))) (node (node (node (node (lf 1335431) (lf 783712101566103580) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8855355975473992138780) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 137999715532836) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 1099009158747635792) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7379454313395251101828) (lf 954870334929666092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987297813) (lf 11678318638) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 1071965573368102982) (lf 778315) (lf 778315)) (lf 9335178535360133824700)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 9298122879135705120814) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 134149948997646) (lf 141302345490649) (lf 141302345490649)) (lf 3326245)) (node (node (lf 990895282651873420) (lf 1080959577745129518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503909063) (lf 123159664394326) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760200) (lf 13288128560) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 1080956280149770270) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269854716114) (lf 1130512369261789222) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140753663525096)) (node (node (lf 86321394720901) (lf 918841538447507508) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 1080980470076670036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 1130537662727225452) (lf 1663131) (lf 1663131)) (lf 70927023743073)) (node (node (lf 30238650327059) (lf 1144046255204073539) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548461) (lf 9298113875234985246772) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 90170020102166) (lf 1990885) (lf 1990885)) (lf 3375413)) (node (node (lf 1400995) (lf 1008918476381487180) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 137997836484616) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 1153049056546455600) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 954870333990141982) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 8265042151815214858270) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610110881991) (lf 138005219033136) (lf 122610110881991) (lf 122610110881991)) (lf 1103514964915290292)) (node (node (lf 1171471) (lf 1144014369366499382) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 98967589650476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 130851011411976) (lf 15101304989) (lf 15101304989)) (lf 3285391)) (node (node (lf 100615985488007) (lf 1134992877669023772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564855) (lf 9371954895824997842998) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605)) (lf 3293511)) (node (node (lf 8412526040113757855906) (lf 16912613500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124504285802504266) (lf 1044920335097200652) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127590573) (lf 134153707094086) (lf 139104127590573) (lf 139104127590573)) (lf 3539327))) (node (node (node (lf 9731907719) (lf 112163273637964) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 9371954882630858309662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054346977352) (lf 16846274670) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1024123)) (node (node (lf 10671480967) (lf 1008918473160097859) (lf 10671480967) (lf 10671480967)) (node (lf 12416622761) (lf 9372026947921477763116) (lf 12416622761) (lf 12416622761)) (node (lf 1843423) (lf 1062926485121794060) (lf 1843423) (lf 1843423)) (lf 3244303)) (node (node (lf 118759605059732) (lf 109962438246472) (lf 118759605059732) (lf 118759605059732)) (node (lf 17181425848) (lf 117661435084876) (lf 17181425848) (lf 17181425848)) (node (lf 7986798631) (lf 118758262374436) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966907023) (lf 9932333076) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 134155988795496) (lf 17114734831) (lf 17114734831)) (lf 123158389719136)))) (node (node (node (node (lf 1597587) (lf 900805692213452828) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 8855392004271011168284) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 70926083956785) (lf 9003074076237361938520) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 11476770955) (lf 1135014320024813612) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 1080963977402253366) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 138004279394384) (lf 1810643) (lf 1810643)) (lf 115457138711704186097745982)) (node (node (lf 46732801187861) (lf 1080987066810892384) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400987) (lf 138550143057966) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 7969732111551181389844) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 12080775220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933703852103) (lf 138552827412566) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404841) (lf 15838576688) (lf 132506789404841) (lf 132506789404841)) (lf 3309929))) (node (node (node (lf 1105927) (lf 774706001822973982) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269854716052) (lf 1269808) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16443662515)) (node (node (lf 112710479126669) (lf 12080144436) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772698647) (lf 15033761888) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (lf 141304358904033)) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058205) (lf 9298167918430513791028) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 9076536757075279380502) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 55528894341157) (lf 1080980468466057300) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746303624) (lf 85221278613512) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941613) (lf 1108016358136594480) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1080950779504255006) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 9298077834343338311710) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (lf 65428660084791)) (node (node (lf 1215997190170861574) (lf 963880277192015939) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076653869361651826838) (lf 8855337969871575646252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 90169349013516) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 10134659209) (lf 819742003264143390) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 116561655005256) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9076545771971115532324) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 738675560569667598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167084) (lf 15570108496) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 107212988088350))) (node (node (node (lf 13490004103) (lf 1376419) (lf 13490004103) (lf 13490004103)) (node (lf 167133284016172) (lf 139648580960286) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709622509769) (lf 16509747227) (lf 123709622509769) (lf 123709622509769)) (lf 2056435)) (node (node (lf 79724190736521) (lf 1135019264605519939) (lf 79724190736521) (lf 79724190736521)) (node (lf 499739) (lf 8855247898978539700270) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 6125057700878335901710) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 237595) (lf 1376400) (lf 237595) (lf 237595)) (node (lf 680003) (lf 131955086458956) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 8560262117887677497380) (lf 15638257863) (lf 15638257863)) (lf 3391835)) (node (node (lf 101716168335497) (lf 7527082315773431414812) (lf 101716168335497) (lf 101716168335497)) (node (lf 122059348295822) (lf 1130493676490096662) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 1098987168514834502) (lf 17114718383) (lf 17114718383)) (lf 1335440))))) (node (node (node (node (node (lf 1106053) (lf 139651064135806) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 9297969746852769595420) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 85222218137622) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1071984262045827152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11342520453) (lf 819749694678155308) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 918828893258481708) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 17181925504) (lf 14564368585) (lf 14564368585)) (lf 114852675792889672121417788)) (node (node (lf 9731948680) (lf 1080980466318344259) (lf 9731948680) (lf 9731948680)) (node (lf 1548467) (lf 109962840309806) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 7969732108252646506510) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 1269899) (lf 1080958478233501740) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 117661971955796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 963877533110681628) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 1107975678689460260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 9445831973799331790956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217805837) (lf 918829992434565166) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 1008916278968844360) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 140747891277904) (lf 1827019) (lf 1827019)) (lf 9445881521099734106334)) (node (node (lf 12147990677) (lf 1135030264486920288) (lf 12147990677) (lf 12147990677)) (node (lf 4094074925) (lf 8855337974269622157364) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 134150351650836) (lf 876645) (lf 876645)) (lf 3506477)) (node (node (lf 6509813789) (lf 918844284810657864) (lf 6509813789) (lf 6509813789)) (node (lf 57729259986953) (lf 138554572243056) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 129749620490288) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375473))) (node (node (node (lf 1543626759) (lf 878300893987373086) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 7896017198347805163550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 16844980272) (lf 65426780905495) (lf 65426780905495)) (lf 2007157)) (node (node (lf 112711552966797) (lf 900827140072210486) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730988573316399126) (lf 17047027838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 9127198728) (lf 6241820701) (lf 6241820701)) (lf 17249050849)) (node (node (lf 12282224791) (lf 92369446895644) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 129752439291926) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 95119098552453) (lf 14362476630) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 738675560435449868) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1098979471933440056) (lf 68726792233005) (lf 68726792233005)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 1135014319085289502) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 9371900839435329765406) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061472918) (lf 14496784472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310323415)) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 20938432566) (lf 9371864818334892130348) (lf 20938432566) (lf 20938432566)) (node (lf 6510338135) (lf 108861046964236) (lf 6510338135) (lf 6510338135)) (lf 3227913)) (node (node (lf 14564139159) (lf 1080950781652107294) (lf 14564139159) (lf 14564139159)) (node (lf 17114325151) (lf 131954818023496) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 7305739405685070168100) (lf 7449944167) (lf 7449944167)) (lf 3244369)) (node (node (lf 96218610196615) (lf 9297870667660967264284) (lf 96218610196615) (lf 96218610196615)) (node (lf 129756131049612) (lf 85221681266702) (lf 129756131049612) (lf 129756131049612)) (node (lf 1957999) (lf 17180917840) (lf 1957999) (lf 1957999)) (lf 109960827043907)))) (node (node (node (node (lf 1597573) (lf 774704902311346204) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 8855337961075482624028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271052884082760) (lf 1130534358420930582) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856716849) (lf 1071986461069115472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13490069641) (lf 918828892922937388) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 819750800967778350) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 1044943975603830854) (lf 761931) (lf 761931)) (lf 9445872513900345131196)) (node (node (lf 12013707411) (lf 1135023662652096579) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 9298113871936450363438) (lf 1564851) (lf 1564851)) (node (lf 8657838169) (lf 9076536752677232869390) (lf 8657838169) (lf 8657838169)) (lf 3178789)) (node (node (lf 846763051944411276) (lf 819750799357165614) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15503794375) (lf 9298239993616737894484) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 891803991053746214) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 139648446742556) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007239381) (lf 11141341222) (lf 134705007239381) (lf 134705007239381)) (lf 132507124990184)) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 13691584588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 1108013062084804712) (lf 2056403) (lf 2056403)) (lf 2105473)) (node (node (lf 14295670933) (lf 16107724912) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 9298077846437966217268) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 6125057705276382412822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569)) (node (node (lf 319523) (lf 1080973871396290632) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 10402881584) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 1062977062656868400) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162487))) (node (node (node (lf 4764917767) (lf 918821190502998046) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060971) (lf 100066161770526) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511432038389123694614) (lf 138004279394352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1135041812513980628)) (node (node (lf 7527046286980976582794) (lf 12214362166) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 118756383326216) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 14429905047) (lf 954848892573876252) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 116560447045686) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 8560262110191096102934) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 99517413499013) (lf 16107307120) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663115) (lf 891789696731144204) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 127556637229126) (lf 139104396091565) (lf 139104396091565)) (lf 3441023))) (node (node (node (lf 1188989884648439812) (lf 107213927809068) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 9371909846634584522782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603593) (lf 15838961772) (lf 48934106603593) (lf 48934106603593)) (lf 1144050111280234678)) (node (node (lf 11745239183) (lf 954875276826345539) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 123156845821996) (lf 12416639145) (lf 12416639145)) (node (lf 6376054815) (lf 134149814779916) (lf 6376054815) (lf 6376054815)) (lf 3195149)) (node (node (lf 14564139145) (lf 94569275457580) (lf 14564139145) (lf 14564139145)) (node (lf 140750240579768) (lf 9372081006510169096264) (lf 140750240579768) (lf 140750240579768)) (node (lf 7449927751) (lf 9076626836764408348708) (lf 7449927751) (lf 7449927751)) (lf 3473749)) (node (node (lf 8486322024707362447522) (lf 1134999475544096796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040681671) (lf 1130534357884059662) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 134154915053656) (lf 16175194347) (lf 16175194347)) (lf 116561319952468)))) (node (node (node (node (lf 1597575) (lf 878297595318222876) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 112160655638556) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 11007123492) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153425) (lf 1108016358136594512) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1138699) (lf 1080971124496269356) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 900818892795478068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680011) (lf 1130534361642156102) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 135249460641806) (lf 141302345474265) (lf 141302345474265)) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 11678122030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 131955757547606) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800392) (lf 655408) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 11275583518) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217428) (lf 91269867634726) (lf 990910679573217428) (lf 990910679573217428)) (lf 7986913395)) (node (node (lf 95117487743109) (lf 963869282075697204) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 14228455508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1130538762373087342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70926889525345)) (node (node (lf 30238650327047) (lf 1144046259834699888) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548445) (lf 117659824472116) (lf 1548445) (lf 1548445)) (node (lf 1876163) (lf 7305649325995941199894) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 1466531) (lf 1080976070419546188) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 10402988040) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1071986461069115440) (lf 15906726059) (lf 15906726059)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 963857187447791646) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 8855337962174994251806) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 12349300792) (lf 135804250415303) (lf 135804250415303)) (lf 1135041811574325428)) (node (node (lf 9961448981879698046982) (lf 918844280247222339) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (lf 3293443)) (node (node (lf 118208171532423) (lf 1144000076923781148) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 7305658340891777351716) (lf 7852564517) (lf 7852564517)) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 17046831230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052440094493458444) (lf 1062934733606715404) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307497500845) (lf 135253218738246) (lf 130307497500845) (lf 130307497500845)) (lf 85771571191836))) (node (node (node (lf 92918464454791) (lf 117659019165763) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688749) (lf 131951999451166) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622509781) (lf 16375513115) (lf 123709622509781) (lf 123709622509781)) (lf 1040507)) (node (node (lf 11745222791) (lf 1080976073842098252) (lf 11745222791) (lf 11745222791)) (node (lf 1515701) (lf 138550008840236) (lf 1515701) (lf 1515701)) (node (lf 17114603743) (lf 1098955282677628940) (lf 17114603743) (lf 17114603743)) (lf 3260687)) (node (node (lf 118759605059720) (lf 112161461502028) (lf 118759605059720) (lf 118759605059720)) (node (lf 17181409464) (lf 8855446073854818779212) (lf 17181409464) (lf 17181409464)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 101716168335525) (lf 95667980976156) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040648847) (lf 10403086356) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 135255500439656) (lf 140203907735727) (lf 140203907735727)) (lf 131952335257712)))) (node (node (node (node (lf 7158066364012550996100) (lf 900827138327379996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 1044925283906158628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184976) (lf 9445831962804215513176) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624254603) (lf 1144008871808360492) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 12215189558) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 138004547862608) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 10537312403) (lf 1080987068958376032) (lf 10537312403) (lf 10537312403)) (node (lf 2056363) (lf 9372080992216517935150) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 828743700665794580) (lf 140752589668572) (lf 140752589668572)) (lf 3326247)) (node (node (lf 855771350710796430) (lf 900819990696493110) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874311) (lf 131956428636256) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 15972810800) (lf 132506789388457) (lf 132506789388457)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 9297933719155262193694) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 2056240) (lf 1761367) (lf 1761367)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 13087703092) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 16107503728) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 7305586267904576503816) (lf 8389402717) (lf 8389402717)) (lf 17249067249)) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 7305658333195195957270) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 10773348927599370608674) (lf 14228258900) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127556839325832) (lf 137997836746760) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478797) (lf 1108019656671526960) (lf 68726792478797) (lf 68726792478797)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1080971123556745246) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 7896161313535881281566) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061571270) (lf 13288562758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975162423)) (node (node (lf 87420906365067) (lf 963880284506996808) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7969732107153134878732) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 12416376981) (lf 900806796556959774) (lf 12416376981) (lf 12416376981)) (node (lf 12819292319) (lf 8265105225299742343240) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 828752495148138532) (lf 16443613413) (lf 16443613413)) (lf 3440973)) (node (node (lf 10846928735012479320070) (lf 7895918118056491204636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285802504204) (lf 747682759824424974) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855504637150434525356) (lf 15838576720) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13087604880))) (node (node (node (lf 110512261111943) (lf 1597608) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 16510050422) (lf 15101272279) (lf 15101272279)) (lf 2056427)) (node (node (lf 79724123619464) (lf 1135019269370642508) (lf 79724123619464) (lf 79724123619464)) (node (lf 1007677) (lf 98967723868206) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 738668407435853838) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 253979) (lf 783720902826508332) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 9372026965513663807564) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8781623046772594769956) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 128105521160359) (lf 7822230220953321111580) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855441318030) (lf 85222217875478) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 8560262136579375169606) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1179715))))) (node (node (node (node (node (lf 1138821) (lf 711654507528044572) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 9371756723147742019612) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843418185) (lf 1044920335768289302) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1099005860212703312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004101) (lf 900814494413422636) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 1080958479844114476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272265) (lf 108862053679174) (lf 15101272265) (lf 15101272265)) (lf 114852565098911132447113276)) (node (node (lf 9731932296) (lf 1080980471888609364) (lf 9731932296) (lf 9731932296)) (node (lf 1548459) (lf 9371846805035894243374) (lf 1548459) (lf 1548459)) (node (lf 6510338137) (lf 8560027918612425900046) (lf 6510338137) (lf 6510338137)) (lf 3490079)) (node (node (lf 1286173) (lf 11543904300) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 11140726822) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 1080949679992627228) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 131951865233436) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879316) (lf 1130538757407031332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363561) (lf 9076897093423981297774) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887797112474035109892) (lf 1008901984982138926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702591025317) (lf 1080973873006903368) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (lf 9445881521099733975230)) (node (node (lf 14295474325) (lf 1144037459110920259) (lf 14295474325) (lf 14295474325)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1062930883168305172) (lf 942181) (lf 942181)) (lf 3408175)) (node (node (lf 158336117096476) (lf 954873081829687368) (lf 158336117096476) (lf 158336117096476)) (node (lf 57730333810761) (lf 139654083887216) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855486620552901755048) (lf 130849266335792) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 819741998096760862) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674252) (lf 8855247890182446678046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151174) (lf 118757658394672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329169461)) (node (node (lf 6346382602072256233604) (lf 918834384642531382) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 1144052855092527228) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 101164197019656) (lf 8389369933) (lf 8389369933)) (lf 17248952545)) (node (node (lf 14429708439) (lf 774704907478728732) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 135249997512726) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 125905692598437) (lf 1144031962760986710) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679563) (lf 747682759690207244) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 1107986671322398776) (lf 132507057873069) (lf 132507057873069)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1144001175226966046) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 8855401012569777553438) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798001593970114710) (lf 16846094424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310192311)) (node (node (lf 9731956871) (lf 1135017070347386952) (lf 9731956871) (lf 9731956871)) (node (lf 20938432564) (lf 116559775957036) (lf 20938432564) (lf 20938432564)) (node (lf 8523620447) (lf 9395896332) (lf 8523620447) (lf 8523620447)) (lf 3260681)) (node (node (lf 12416360585) (lf 10604380190) (lf 12416360585) (lf 12416360585)) (node (lf 17248542905) (lf 9372026963314640552008) (lf 17248542905) (lf 17248542905)) (node (lf 7986815079) (lf 7969822192339821985828) (lf 7986815079) (lf 7986815079)) (lf 3375445)) (node (node (lf 100616656707719) (lf 900812294920405020) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970472097464460) (lf 137998239399950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929839) (lf 127557845188696) (lf 62129856929839) (lf 62129856929839)) (lf 109964250185800)))) (node (node (node (node (lf 1138823) (lf 878296495806578716) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 109961632350236) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271053890756680) (lf 747687708499165220) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 1099008059235991632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110512261177481) (lf 918841537910636588) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864357) (lf 918829992770109486) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 1130531063107223622) (lf 761883) (lf 761883)) (lf 9445872513900345000124)) (node (node (lf 14161191059) (lf 1144030862041055299) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 8855401021365870575662) (lf 1564843) (lf 1564843)) (node (lf 8657838161) (lf 9530114062) (lf 8657838161) (lf 8657838161)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 918829991159496750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490512007) (lf 138552693194836) (lf 13490512007) (lf 13490512007)) (node (lf 1621357445551800420) (lf 1107976775717748774) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 774711505488019486) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 16845684774) (lf 121510599237781) (lf 121510599237781)) (lf 140753663541484)) (node (node (lf 95118293049483) (lf 11677491246) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 1135019267558703180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (lf 70927023841393)) (node (node (lf 7822230220957683957892) (lf 1135039055815114819) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 8265096207105371308084) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 738672805482364950) (lf 1892581) (lf 1892581)) (lf 3244337)) (node (node (lf 1351843) (lf 13422952520) (lf 1351843) (lf 1351843)) (node (lf 12101460473106039095304) (lf 698134917183275016) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449976939) (lf 1071984262045827120) (lf 7449976939) (lf 7449976939)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 918841536971112478) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 9297978755151535980574) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 138004547862576) (lf 119311441748167) (lf 119311441748167)) (lf 1135041812513980596)) (node (node (lf 7527046286980775231620) (lf 13087719478) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 127552476479496) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 100615985488019) (lf 1080949682140479516) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 8855401025763917086774) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 9076843001849941131286) (lf 7852597349) (lf 7852597349)) (lf 3227975)) (node (node (lf 125906229502117) (lf 1135039057157390448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 129755660517446) (lf 132507057627309) (lf 132507057627309)) (lf 3473791))) (node (node (node (lf 145140366778374) (lf 95668787241006) (lf 145140366778374) (lf 145140366778374)) (node (lf 1071952929991475342) (lf 123155906297886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348809) (lf 16846258284) (lf 53332287348809) (lf 53332287348809)) (lf 1112522164304265398)) (node (node (lf 10671480971) (lf 954875284275494988) (lf 10671480971) (lf 10671480971)) (node (lf 1515703) (lf 9298167914032467279916) (lf 1515703) (lf 1515703)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (lf 3162383)) (node (node (lf 101165137297544) (lf 95668787085358) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750240579768) (lf 116561923440716) (lf 140750240579768) (lf 140750240579768)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 94568469331996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729743) (lf 1098963530759962638) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 140751984918616) (lf 16175194343) (lf 16175194343)) (lf 117657408553027)))) (node (node (node (node (lf 1204363) (lf 810733699330375708) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 9298077833243826683932) (lf 3020251147) (lf 3020251147)) (node (lf 14295916691) (lf 16845668388) (lf 14295916691) (lf 14295916691)) (node (lf 70926084153393) (lf 1108019656671526992) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1006739467) (lf 11543273516) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 12080971828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 118757658394704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023792239)) (node (node (lf 1220629) (lf 1135024762163740739) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 9298167915131978907694) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1107963581578215438) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227943)) (node (node (lf 1302559) (lf 1135002773273673774) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 9298239994716249522262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551784008) (lf 14496235568) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 1144021518205829148) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1134999475678314526) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 1044926383417786406) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577896691)) (node (node (lf 112709673787525) (lf 1008905279020490804) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 1080981569588297814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525)) (lf 141304359002337)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (node (lf 2072765) (lf 9298122882434240004148) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 7969732112650693017622) (lf 1876131) (lf 1876131)) (lf 3506485)) (node (node (lf 1351717) (lf 13691387980) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 16845438984) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1099008059235991600) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 963877533244899358) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 109961766567966) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 16845832248) (lf 119311441649815) (lf 119311441649815)) (lf 2023543)) (node (node (lf 1215988393071165446) (lf 918844288233209928) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653869361651925142) (lf 100067101294636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 135249057988616) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 118209782210711) (lf 774706006990356510) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564831) (lf 138550679928886) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 7969741127546529169444) (lf 15906709733) (lf 15906709733)) (lf 3375433)) (node (node (lf 8412526037914533249156) (lf 1144052853481914492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531386380) (lf 1071941932861472780) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127393965) (lf 140750776959046) (lf 139104127393965) (lf 139104127393965)) (lf 107212853870620))) (node (node (node (lf 110510650499207) (lf 123156577935456) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369155862660497452) (lf 9298239963929923944478) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441764553) (lf 16375832692) (lf 119311441764553) (lf 119311441764553)) (lf 2072827)) (node (node (lf 11745353871) (lf 13690830915) (lf 11745353871) (lf 11745353871)) (node (lf 12416622761) (lf 139649520484396) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 6051198666989325418510) (lf 15101321375) (lf 15101321375)) (lf 3162391)) (node (node (lf 118759605043336) (lf 116559508013140) (lf 118759605043336) (lf 118759605043336)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 7969885242734605287460) (lf 16040927463) (lf 16040927463)) (lf 3277145)) (node (node (lf 92919941079177) (lf 6715425576528734748700) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845455) (lf 16845537300) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 134156257230956) (lf 16175194287) (lf 16175194287)) (lf 131951059927107)))) (node (node (node (node (lf 1089541) (lf 918820090991370268) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 9298113862040845713436) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 1062939682415673380) (lf 64327403610133) (lf 64327403610133)) (node (lf 111225898279995991998988336) (lf 8781713156148537688168) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 918844286421270600) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 130852286480464) (lf 2056413) (lf 2056413)) (lf 141304358953199)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 100067638165556) (lf 2056347) (lf 2056347)) (node (lf 140752589668568) (lf 108861583835156) (lf 140752589668568) (lf 140752589668568)) (lf 3375405)) (node (node (lf 999886538786652302) (lf 954863186225037366) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453641) (lf 9298240000213807661152) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 16375513136) (lf 128108474212521) (lf 128108474212521)) (lf 3244399))) (node (node (node (lf 1543577607) (lf 783715955963707422) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 95668115193886) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 108862053597232) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243)) (node (node (lf 95118293049477) (lf 1135006070465912884) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 1135039058768003184) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693)) (lf 17249067233)) (node (node (lf 12282159251) (lf 1144052852273938499) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 9298239976024551850036) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1107967979624464406) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 10773348923200854310916) (lf 1135023663994601556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874296258696) (lf 1130534357481406472) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 108863999754296) (lf 68727060930637) (lf 68727060930637)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 8855392005370522796062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 16845946950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69826975031351)) (node (node (lf 96216999387275) (lf 1080973874818842696) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 8265060173910305767468) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 91268860657676) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 14563860629) (lf 918821195066474526) (lf 14563860629) (lf 14563860629)) (node (lf 17114325175) (lf 117661166649416) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 972867685371478052) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 10847144907794593103878) (lf 8264852999531353325596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306960629901) (lf 10403037198) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 15972810832) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 94568939913260))) (node (node (node (lf 9731907717) (lf 138551552704636) (lf 9731907717) (lf 9731907717)) (node (lf 3691421747) (lf 783720904437121068) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 16846340214) (lf 14564384969) (lf 14564384969)) (lf 2072701)) (node (node (lf 79724123619464) (lf 1144026463994478659) (lf 79724123619464) (lf 79724123619464)) (node (lf 516123) (lf 8855256906177794457646) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 6789140487533087719438) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 1286299) (lf 918828891647868972) (lf 1286299) (lf 1286299)) (node (lf 1663171) (lf 138552156323916) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 9076770951952484466724) (lf 16577847527) (lf 16577847527)) (lf 3473755)) (node (node (lf 128104447402121) (lf 7896017197248293535772) (lf 128104447402121) (lf 128104447402121)) (node (lf 130856783528078) (lf 137998776008726) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 9076843028238220197958) (lf 1974385) (lf 1974385)) (lf 1597584))))))
set_option maxRecDepth 524288 in
private def p25926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a27b2c5570b62188c2ee4f6386b238ea79dc04f1e763cfa21dc1b11ced10de21b849b08753cee79d871c9ec30e147afc0d90de61d3a7aec4d9031d3d6e25584a508b93d667a98a989eaf06644b34f5583be09e4395c72b0e293d4e1a982d3060a0daa7a8c08d12f51bde3da86f688630aec0f042a3855210c4329429d85460a741904f4f878e0ffa037c1ad00dd3d3631f83209e970eec2d547198af60df41d887188a7f14f429f801c85930b241904f379e6e1d4a366c37d0af20ec43664f498ada0e12778c5231de501c60d881f080df15cc778400180de00040384f47859a07c27a2c5751de53d0e23285d89e8303b40824f3f835a15d40f04ee1835a0aec770806e9e7b093c0ef4efd8d3e15d40d683771dfa19b42a0843d0bfa0e1c12587531e6e077a79dc7490eaa3baa15bc3650a06068209cc1ad057604e415b81e09e7319b4337857f07b93cde3c1871a9e5f1d4c797858c9e6b12941f04f339dfa3cc62a085fc9e5f1e0c3cd4f2d84a2077a795c5db08cb1504326446388c6128c2324f298826118237cc2c10df13c9e3c186e885b7161402b839685b30b6418682da9e4b00b407d86709e4715642d446f9835a1be2790c3591c713c7e0d682bd03c23b4c2ca4f1d8e2e1bce3d786f29e37151429d871988ae0e5a37cc56b0096078215bc7190f421be2159c2b7060a0aca78cc4f90716117278bc4cd09e2146273bc0631ced3c56279851c9d0f0d8c7434655878e0fea328c6471439120626684810a31178e32a85330ca1177e2f185310bbd3c4e3e087238f561c8a788c099018d3c3e077801c9e1b17941fc4f0b86b60b4a784c52f1e0f14c42fe4f03894e0fea725c2610cea392a3cec7490f391c8678187209b1b15a42b58d8c9b4f026407c4da389f212d2338c099019519b6336853b0ce118066d28da70c02368a782c27f1d7f0c0475f87b89e071ef43e54e5f8302397c25a41f38b0e07ca780c4cf1d653bfe1aa8e8e8a43126429047d389e61464290c49d07f1147e29084990a3d1d1e3e983010e961d1a161c2c30e731f343d987389dfb15fc34f866a83470d840d1419382fe064a77dc3550bf93be604c80c89def06140bf80c89deb06cc10e801c8e9b0e143a6806e9de7010c7684ef1857a0782777c35506d53bb607381049dd715d41c2c37707093ba61bb804f070d3b9e184831b04813b960d885830a913b8e0d682c100d23b860f08edf9c9a1b82228c11108a2107276ec4f307f53b6e0fd858300aa07ba758c0511d613b66035870f8e1e1edc3714ed78f2e1cbe3d7872e9dab077c769ce4d0f251cae3da872a8ec73af43b14ed186ee0e14767c06b0e9b1d343da86e09d9b0eac1ce8bb89d97086c1354ec980a20fea763c4211d8b1efc3b5c7b30ed53b0e2fd80f907f518f62a4867b0c7a12d2760c5770b493afe3e4873e8d0312f43404ebd8f6a1d3275dc4a109660f8a0dfc1ab037d3ae60288eb780ae0fea340c6730d013ad62bb85a28c7319ec31c4eb389e6146231cc63909693ac610d809f01f13abe325868e81a3140c1b286a8819b033400380d09c9f0d7472746d189aa0f8a246c32d0b8a1a120d0c18103410f7627a86d087af0f5c24683dc9d5b12e423885108da319e435f869186b21aa21bac6770d1e1a4431b855d0a910dce1ba830306e51b3e00186d10d9d3aae71f87849d530d8c35547ad8ab607e42d3473d8c1215942ca46d38aa206fa366c455072d149e39d873d0d9a1b4c3d687990cc2149c2c94ea78ab21692752c28105a91aae33c86aa9d471e8439e4bed89aa12d25f5cbed17d612d2750c7950e271edc38746d78dae1c4a050c18501411dde3d087769d3f133c74ac3c707c51c0e74a87029d3b19e40f985830b0e1aaa74dc58703e13a660d881f29d2f0cfc0c84e958f921e12749c12102560072748c5410c9d3a3e10d8270832313640c84e8d89aa10d2745c5fb07fd3a2617c8e6a834714040c080f7034539d60bf8e749d0f19e427f85fb0d513a160d8858903e53a0e19a83709d030cdc1b84e7f89b2049c21d4e7d85f22b12739c17f1ce539ee26783e29cf319dc3484e778b1207c23b7c7c90edd1dd637e87868ee71e2c3ba46db8db61dca737c17f1cdd39d626e8e73866a064a738c3331cc538d626e8e349cdf137c1a181928f4b16c42ed461f8f4a187a3e3c7350f661efa3ddc21b04d91ea62bc85a28f4f1564327853b0b4516b6297866a8b5716ac29785ac8db31b7c3e146218f76170436c87a70c411e963e387c90f491b7636e87a89cb30cac72c4e6d9c7e1ee2735c33306d539a617c836a9c730bd471c4e678182064a732c1b3036a0c82731c21b048d3986183826c9ca719cc72946fd8f7a1bf272fc111034139761bf83810969112e208844a9cb717041194e59899617043424e57867604947164e5585e205d2729c4cb0d05394609681769c9f06040a281a09c9b1ed438a478d8d9a1e342964e4b8d361f3c394c7ab0e513926085801c9c8f06040d14e458f7a1eea721c7c90e0539063e887078f161c1a71fc7c90f8d38f618282d49c770bcc71cc33106d538de29687930f6a1e3271ac17f018a0cfc0c946df8dbe1bfa719c987014a26da718c5410a620d0c26f8e2d03221a4c0928652832305fc09381909c5f150429c81810342051c0a2866e9c5b05fc0c84e2b812205da714c3cb07f1) (q (ReplayFast.packedGroup 6 0x165e03782671acd16562cb85230b29359e0818d5b9356356c6aec96312b9356e0cc850b1a6d355e6968d551aae142c2208b5c9a63022c6988a309a77015c2924c199832306c25a4d3185b2269c66e80951539346e0cc8d3892c714040cf495b85b2258c4ad896b0cbe35b404a8d5a99bb066469649a7833234c204ac2bb057a34ea037ccdd00a601bc2928095005e00b44d34cdd80a601bc2928d7102c638c2037c06f1ae202540168d5d005e269e0b1807f13521bfc7338267031e10d44d58949134e11ac66e81891a3501be0298d690f7a116c6b880951aba058c03f806f1ac23b8a6aec05301b2354422d87bd00df014c0b0816300de359a6a8ceaf1add03661d38d74812b02540298d7101b214946ae816302c2099c6b38d650a160e6c5ae843f1ada149c6c08d509abb014c06c8525012a35c40ff82071aa233fc6ae8d65008e1d541cd81631acd03660b180d89e3b011c7a34d6b8ad6077a6b4c581072d036604a8d711ad603640b08cff1ace35a46b28d5d0092142c77ec5690c320e143b1c763081d3b8e28589aa9ad702540298d71072e1ef42c081611ad5036e023824f03be3c7406d4d6b9ad633fc6b38d691aa20e9c023873d1ab93abe1ce8d749abf3e1c6828d5f0eaa355a38ec71d1dd5399e25184ab07f535fe6ac85aa9af702a400e4d77849e1e8a6acc6c706e51f263e58e450e951e7e27b8e468de7134c0c740d98f9235dc1ce8d7a812b014c6b8879f02c635640d885270f7a0ff4133858303de01c4125813f1c62399c6828d771afe01242b883850e9e1bcc06c809510e200726accd711ab2099c7188e671a0a355c6bb8d5f1d3b01243aaceeb0aea093c38ec7550e3a077a733c50b1549396e31385aa9b033bac3a78765081e17fc2d54d599ae20e5c22d85250ac616046ac806f0a160e9c5528d619d6613cc2f54d599ac2341c6ac8d81049e011c30687a29cb3160c0f74e319ae60e6c6b74d7d899a3c526bcc4f30ca91ec628083651c8d096e30387b080df34146bd8d571afe011c12d806e8f6f1404723479f80a6058c0458d731ae20b7c285879f1af2082a3cfcd710a161eda12dc56b008e1c6c3a9825b1aee0e741c2425b9c9a1e4c38b879f0ad60e5c2c0825b1af935e63de826713561f261d3839b1af11ef62c483968f6f149413389ca8a4b15ec1cb42679d6613cc133425b8c0e096c29247b58afe3bf23d9c03f1dc504e62b581388f6315ac78f47af8a9a3d5239ec56b0e791eae0d88e9c8f4319f47184791865a396a3c7c03d1e8d1e2e0208f3c8da706ac369448d8ce612323c4c6771d5d1e0e26e8e668d0f19cc34341bd835606f20e0c1ab0381062e0bd818a833705f40cd41dd835a07721c3c377070d077e0d681de8d3b19d434e46998cea1a623a5c6731cb11a0e339868287130ddc1c446858ce61a1234dc6750d351c063a587008e871e2c3a147818f161e223b0c78b0ec11b563c186d48ea71e0c3a9470b8f061c2a3afc7ab0ebd1cd63d987348e831ef43a046cb8f7a1b2a3adc7bd0eb51de63e487788eff1e843d847098f421c223b2c7af0ec91bb63db86ec80071ed4001452d8f2214b23bec78f0a59125e3be84968ef71dfc24b47798ef2125a3a1c781092d1d063bd849686031d0c18046cb8e820c02001c6cb00051b5636a80029e571a242ae8f2a9ebb15042ed4f4982fe3d7278bc0491e9111d623a8f169e37018478d4f3f809e3cfa16dc37d05b511461c084509dd7013c7754f8986aa39aa348c6790d211eb62be87ac822b060c08a46438cf6190a111c1b304451a9633c86a48d4f19e435346a98cf21aa20f7c1b103dd07b60d881ec831b05fc0c6418f82fe063a0cac17f032907660d781d883af06bc0eb41d3835e074a0eac1af03a907ae0d881ea8b7319f42dc468f8cee1a3a346c6770d190e5e1be8396850f06d4143441d870210720e8c1af03a1067e0c0819e833b06040ce46938cee1a4a729c32f1ca5149e02f85269d5313fc754445b8b0a116a068c67901a13a160318e849f0f01240278cfa9f0b0c5418782d49f0706244a84f81803a14f40f74249827a0072122c245060e09222f5c49d07fd14962f585250b1d3dfe0cc8a569db703b40814ed587660df422a82da8e8b16c42ec46ff8932099e24e83fa84c71bfc180878b0e8907c60fd805503623b6c2c1826304ce07c23a4c05503f61e7238ec7490e3907c60f882c706411cf60d6873d04a23b527bec3c707cd3dc62bf8f709da73b4c2c84e298b6238a274dc18913d5149e0d882d11d350b962b482bf088a149c1724f7b8956119a7bcc5011eef0f1c1fc479d83621e727bac7870ed31ef43b446e98f061ba40004f738a9e164a0f0c1ad03c110c60d6856b08613dc634f866883e7017c0d882d103e53dbe2b483849cef06c473b406d804601b2078c0f100393cb60d68f2c9cef0b2c73b4f478ad63cf23cec5871e8d1bae375879d0b213db63ce86ea9d5317ec7544f558c22164238cc0610e3110ae21584b487e70fcc25a445b86fa018422d839688030f1c25a43fd87fa129420046ef8f6a1bba3cfc7af0f3d1c5638a87b50dc201a2395c72b04ed16be2ba804f035a09442d747a3835a3d522d7c5af03be17ac38e87490f453dae27a851c8e771c543da873b05c91cfe3e4873f06013da61ac86bd06e13cf60d68f3c8a2f13cc28b4f678c6e) (ReplayFast.packedGroup 6 0x360605c81929ae715042ec41d1806e07426b3c35103361a64098865705ad34f62ad81d29987134c7394cbd89a6064a65cc35305de0dba026cd3d197a013c0268cb8997b34f4661804b197934f601f8041008634f26b2c55b1ac700c40ea4d3b876a34ea6afc03d00d1016602c8e489abb15d40ef40299db200a22dac10d050d0c0602d85b484c315ac0208d6b03c209fc1a382610e520c026adc56b0aa218642c84d578f3616426aac035020d025621e82b9012910be02d842e8e671cfc39982968b2715ac2c94d538a82194a12cc551004a15ac01e86e30dc21c4c72686d303821e3c6b581e104fe0c9412a82590e3f1cfc38f82329aa300d40ea470f8aaa0a4c034870f0381342601b8d089a7307e40eb463b8c760a1a69bc05f059601c269ac0370ac20aac0eb49c3935a0e2c4e14d338ee2111a698c55100512946528806a9a5f0d4c71c4a519e4e2942696c569074a0094229c55108a5346e11183208b6f16dc1114d19804200f403546eb83ea39da229c6eb00d5113e229844f09691ba6374879a84b7159412d4d0d8ebe1dea685c22b04ed0fce1f783f28adf15bc7964d098406156c683c2a503ad340e1478d029a0b15642d14d038aaa0702680c28105ad33fe2bd83b10b5133f62c481ee99f715b402180211da133e63b2840c805300a411581be99ef012c15d81e099bb1dac24b4cdb8ac2075a5aecea10b292a9613b8aa39dae165254cc3391cc5295605e83e494a7050408a471b8e261c6a528c79b0b29290e2098da29463128c28c49ab808e093c2b587a2935311044d446ed8aee1bb2218c04b08621cee15d873a934f00c4122499d86660dac4afc30f048d257627c8f4e92b714040d043eb824a0cec26e8e2c87cb0f9424e83ea929315d402782510e391ede2c480ed03dd1ed64e289cb0eff11ac4de47779d2a0f1c24c83f88b6b09a42c18e98885f09a472c442b885e10aa2cbc2ef06d508ee11d85b50b2d1d560248f1704a63d7a330c58703dd16362c686610efe1e623a7c4a309560ffa38dc7950b191c2625484b307f51bd629c85d88b2f026c11144a586b20dc2239c35706e1103e1ab87b685b715dc2ab86230b49009e01382db1ea10e1e26e8752870b155c2d242e58812273216dc091004d0b3e266843484b70e143038f2e834f3af477540d98a06391a06bc4cf07c102560f08f37070d01be252851c804f01bc6b880d701b211cc0b4816d004e340c67b8cff012a022c03981a70ea2096c683857d1e4607bc03882b31a160d6c1488a431afe0dac5918335034a27e212dc1a719fe33f467c861915461c241728aa7026e35646868a99154a0b3c0d2836b066a279a0d3ccff19f233ec15d8f58812b035c4d7402788e6036406b8027005a01bc04a81a7011601cc16d859704b61bd216dcd3504b7066438441a7834e103c0b686f51a6a35946aa81990576257416d899c812b05b40b4802d012a015412d808b0e3635c40cc874e8ea306741ae836103d51d3e1fe8e6712c6160c42581ef014e17dc05683cd14aa29441fd840909e6294a38dcd711a7234bc1fe86190b062a9c2fb81ee84b7096c207c1991ab9096e6b88d391a5e1bfc30c8d5d135a1d546ac89aa812b05a40b68751012a022c38d8708812b025412d8d5c812b01246b88d2d1dd60ff437f89630e9e3cec4ae8765057202543aa89ab081e13cc28e85ff0f691d560d289490ea70cd471647519a6a06646ae808b0e13258c518447381b211cc681806f19f2341422080d70eed11ce23980d901ae01bc3a9808b00e61c242cbc57d03de165c1fe46f580921bd4696447381b2035c0378d7108e633e468387511a0911ce239806f01ae036402a8753011635c41fe826712c6160c0f785f70eaa066451847559a6e34e4697850b0c322d82239c0d901ae01bc6b8870919f2341c67d8d051a0615ac027844108e51c2606c80d700de35bc6b8826712c6355c3848b5d1abd1d4e6b882671ab51c6e66e825b0e13011c69a86f58eaa34ba12dc9a719ba0aec12d42db86ba067212dcd1b19ba15ac02381e10e361d4c77581991a6902564d3809519b9036606b806f1ae2015c16d85250f7a35a406c816d12c61bd467c8cff1a1a341c67d8d090096096a37acd3112ba0b644d38cdd012a2672378c3ff078e04e604e80c881b301bc06b80d912c63dfc69940d99ace341206bcd7100de03640b4816d027235441fe857701ae07fc02a81ef0b2f17dc2d540d79ae201bc06c816902da04e46a883fd0aee399c37f80d701163c8c21c84890b5613cc313851c81af35c46a883fd0aee258c73386ff1a6634040cc80d70872165c4ad8669091213cc28e85330ddb189c2d1459787fa13fc2f9865512ca101c4af40d78aee15642d185f301ae256a09cc0570a4a1ef409c8d00834f07fc02a809281af15e47b340a78362160c038801d008b0a1408a40279a0201bc2cb81691ae2009c699819912c6040c4ae40279a0234cc0228cdb1a32025c01381890332035c37886f50dda1c240538405034d04e66a98d33008e34646ba8d630212066409c45978b2e34026b6c4a50a31165e6b88d6d01b2165a6b6cd7101b201bc02b8d691ae235844b18d331ae62d760cc850b14a5036671880570a4a03646b947779ae2142c1338b5c8ea3340c02684410ad211ce1c387510eee142c2394d6799f20b6c686844316bd))) (q (q (ReplayFast.packedGroup 6 0x3fa5b6c14b02e92d9e2ad81d896c7134c72b4b618f9a1a625a3c12516491ade26884f50d6e1472592c3431c591b0626886c0960f02ec0c74a0d86b21afc80d46878d8e147a14bc4d12011072e14b8a570d0e072a4fcc58703d9072e5548add05f22c1c5a38a0d1fe6072c19a833113f1072e17c836b061a2c9c7d28191024a0a640c682ad035e07240e5864d0a8a26bc04580a902ee05bc24481411e7528365a382f916c22c940d2833116ce28347248695024a38b426f86c8960f2c1c5a3ce490d8e2d92583c2f9160e1ab41b94b0796c640b417c8b4716ce2c1c1a2836a96cf2d9c5a4c35906d52c1e81582f91fe63da42cb8b6d160e3edc5a44b4796c640b45b2835120560be47f9859716d22c145a38fb7842a09fc7db502f88360452816c3351f4940ae1aa8e68a0530cd42cb5027805e024a812c3370d8a32e2811c16b0a3d1a1e34389aea0430cdc73c501f866e1b141b8501d89e211f4230849b0a313ffe27783510cbe3ffa80dc33105ea0dba80cc05b03d508ce13a82150b860294119501788760ff280ac45b0f7a0b522e4c5c90f7d404e2f4900b86a213bc34d4fa789ea146a7ccc08b01fd2c8e1ac86b906dd27e64fc81a516453e4e1778eee8d0f295c14b868715ba2d8c7d284e9066a39d45ac85c308123e647d38b6b06a23e4c3598f8d16093e4e7c98eee9f4f0d647d34f9996c62d642048add0b863e641ac8f9306d53e665b18b690d6a13a42ff8b6b0d920d447c68ed916093e56092818c8c3f102430f471f8abe0752343ca57052e402c8008add141e2da434380a516b2133c7b58b6b06a213bc357874b0f7238fc34d85e50bd21c7a343c5c106561a1c5ac84cf1ed62dac1a884ef0d5e1d2c3dc87c11c7e1c8c34d8fef0bca1c7e58284f301da3d3a343c687164e403c7cc46878b82132c339832b02fa0cc417a9011160a0d3410a82751fde1c7c392872304fa1b7c3e0818b0d0e045c7ca501186aa38e2807c32b1d42191c38087c50d0d402e2ff8335032239d42698e2d024a2d648068add0b86177c805500d8d8a1a3c73c8d538aba354c2ee500b96b6178c5938b690c8e37da804c6c51cf13cc629d8f30a00f131c342500589a63daa7c6c2751f19400e31f85b4a00313443628f148e730cc41b7469d8e721a727ffc1370d3a39040cd4f6b8d7e3daa7fec27f0e8d0a2e145818a9ff7134c78a4ff987b2124c2884ff7822e06327fac33506dd3fce36183729fe315842af86929ceb02ec73a4fef842a09d411946878b8a131c3434fed868639e27f5c4c709193fa61e383e09fcf0d0c0c847c78c8e1f1a7f2c5f701da0ffa7f1c08b05ee05da360c6c11e293f262f2869a8b931dac21243cd879a3f222e3c5c90b8e15227f0c07f020d165e1a985969fbf03b41354fdd8652191c3414297852e295a7edc2ed06d53f660e1828305593f5e19f80b9031a0474091807301163bd47d94fd580c205d27e9c4cf0a313f2e05a8fca9fa31ab428f4fcf8afa168a7e6c5e90d353f2e055801c9f9303840504fc7838608227e2c1e705a53f0e6d183d29f831ce434c47c786521f1c3414fbf8b0607b279ec33f1e793ef671f869a9f77105c08a4fb981ca09aa79ec4d31b010a5e19989af052e0d6479e836b06e238e417782f90d5a1ae45a38b631f723e947d9c0b91f653ee61098b27069209fc5b48fb782fa19cc25e83290e7e1ee434186471f4a06445ad4fb3831a091c12081231f653ed61208fb38abe075a7d8c3331e790a5e14b8b6a9f530d641998fa78d720dc214cc12505610a5e1998299052e3e9c2ff869506e63ea43644fad83863e3c34482429e6715fc7994f8f83860aba14cc2971f5a3e3c17a82ef06660dc418782989f5f0ccc76c4fad86663ea27d5c41308bd3e9e14b83331f4e32e41b88373061e0bd414c8fa9935e3e9426f8d8085332da414c86b116c50a6614c8fa49f4f0a5c7d38f8f852e0ccc7c78fa5135e02e40c68167020d3e9e36189ad16c206945068fa3817239ba7c7c6ad16d23e3c7d18fa596c606945074fa386660dac1a9830f053306445b18b47135e2c9c5ad84bd017209fc1948647031a09043418117036e1efc39a82989f1f0ccc5b189af034a283c0928f8e9f2b19141584f8f8172063214bcf8f1f2a3e841998cb906e20dcc18782f50a3e0b7c2418a0f168e2da45938b5b09960a5a7d0c4d11e293e7e278847d0a353e567c78f949f3b0c341584f9b88fa3aca7cac6c70d8a1ab4277835106662d945078b69065e132c4d78f9306d63e241878b050bd23e527cccb5b1f2f13342418eb29f2b1a6c3e58e450d0a16ec2df8247017a2d627c9c2f915513e4602d801c9f1f330c05c89ae9f1b17a430f4f8b8a6635ca7afc4d31ebd3e1e3e187810a213dfe2e78f67817a091a30fc61f0d353d7e3638f149eb313dc7274ee38cea197c13f8ee29cb30cdc76c473786c2396214bc27f0652191c08d82970e6e1cd436f87bf03161a1c05185bb048d3d5632f8b948f8f1f1c14b4f5186d63d1e18782429e7b0d6435f83709e77052c00e4f379cda1a0a797c69719053cb63a187d09e3f1dac2104ee38e8e1a7276cc35506e13b5e1aa8270885310a425a4ed189a61d4a757c65f0d31128e25184329a1b34341e94ea1864a13040528e638236062a72cc0e90f3d392617c83728ee71dcc3e84da38ec21f0a0e9c56103a5) (ReplayFast.packedGroup 6 0xdf41fc4881896601a4044802f0952155c0ff857d11020fe2437cca31791202e31485a4811301a418d8311030a060440588a5011209b483480f906fa21ba440c3b50b5121be0c1818500fe0074045886e8113202c0448880914b202c0448c3b110230b41288c7091030fd462d480b9876413c405486b97d2093c61b480b97920c4418d826b0612202c120817f10d6220440880a51d762292435cc3b17920c4418d826b01120c24405824100d2060c0c289c7003a328c4be808114fd1f7e7b283fe811312cc254838307f631641c183090636202c1208c6100d230ec25984a1179241a465283e301120e74634408982fe06043ef81cb0112020c4a28975014a25b23efc183030a00745d78c1d045621ac04787de983b06140c08c1d0c32023407c85f70fe9329601783090636202c120905e98b30c2418d880b048200bc25984a107c6318462c8c3a994708ac60a4c598a8614d42ee8383096612a41fc8f650c4a30b46348c83009e0e742878efc901701a4017880b17912eee04681ca901706140c181af006200742af803102fe307c10081d7054a2fd40c4880a938f0df462d48ab835e00c400e48a986360c440c2818101f20fd4136486b83060614435886d003904661c1906880d322ac5dd8069190e010c7488c3b17a222a463484b309520fe41fd89c71e8a30d462c81191ae1271e4548c69005e0e645fc48ab805e22a40348c690aae12cc18d83090952271c1e78bb51d220fe41fd86231eca09044558c5918b6327e7a28c2c938f271c5da4c5983f210ba60cc2f704112fe62ab8c18938f00bc454806918d2155c4e38399073e2fe46498c198c463ad25fcc4b309523c324e3cbc9115201a4634802f09660c6c18484a1138e06dc12083e318b63d945fc49c7915201a4634802f09660c6c18484a9094212bc62c8241183233ec4e34c5980d2316c01080431d9e316264bcc71192e2f7a62cc8a918d2327c0fc8c58993f12cc25083e300d225d408084b309523bac1fc8c97885e30b262cceeb18592fe667d8c70938f417c61049c3984231646848bf882333bc40144069915231a408c802f06360c242ab80690b62188c16d81f90482418a34bc1fd05b501a601785570232162461d831b09520c44257806903fa39dc67e8cff0f3a09c435584610a4a1edc4e18c9f192e30146518443138e1a5c2d286291949270e1cc84a9095e118418886ab18e2319463e8c010c1a110c4e189c70c523cba034c02f0aae04642c480690732342c184831106d925e663283a918c101a608c8c3b175e2ed403485ff0b4233f412580010dca1cbc13c406986120c441b68bc918c230ec5da84b309420f8c0c2818306fa04640d8801d003e00bc6388c550c1a000437187131a0607e403487b712f1340e18d8309048230542ef8d030d1231da685c6290b45046608c8bb4838b01ac76f856e82332f247b0857b06fa419c1cc84b3063612a418884a1030a06041f181c504da04641ff471598c230543068d0a8b4f010438a856e838b00bc2ab831b03060c240c285b10c4617742d38241038a06bc00e506798763d84017855706fa12cc18d8183061212840c283e320ce16c431185dd048206bc00e81c505b5419e6168021008201ac3708e4d0ade31c27b0c8a918d11d565e38c3918621d545ee4e9180422f2260fc30906220daa57dc4b30952100a548ce910bb50aae01b82aa93e70efc0e547f1812e3d823f6c7f108d61fb2455c3991d6a31a2454d06704a7307c5da4119820e03e2034c03717ea0084638831b02fe0c441388bdf012e00f412988ab152227cc45481c915f6046436786e300d141ae1de81ca9a5b010c6965069896612a41fc4755812e1d52833cbb518761ba42ca861918c141962d88ee4a0c73aec2ee453f8306061429f505f8aae12cc25086230b620f8c2ee505d8aae416e31185a2978b060c1888317030205640b282d4805f00bc61d4baf8302072a017c02f18d9223601f8068805f0c2418d8247111a417c5d7822f0966128401783e717760f4482e402f975e08bc0bf802f17ea062403f8946975f12cc2508baf00620fa45e2905aa0bf417c5e4506187560fd4646505f896612841f3822f00ce0c2418d824720964176083897ea0b7412c57150598e261cb282bc72f04f54156020856ea0a715f40f74c1f875631825eac45505ad2f1660f8bc517a9307e115822f183d41468288253049e30e2828c4b3095212842578bdd04a22faa446c88d1875413e616824f17bd223663683090636091c25984a107ce2f24117904b1119413604785a1077922360c18185111a223c00e504b97920f446304bc5845a2f123c4c4d7067a1e22824c1e305e2083a823c471135d05567378033164905460a88155003940d6273867502f612fc3a042ab855640d2822c22104e1410e1bf83e082af0d7427e81570341410629d852f0ca540fe1ae8145033940f627e8147033d40ee27e81470341054e1ae815303393ede23c8fb6a07313e47bd84029fdb0d0c3474fb989be3fb2592c4df16490796183830303ca3ee281bc08b020d40d62b081d8968f137c5a341e785e2079c1044273892a108a137c273061e09ba7a4c1271e913e5619d8f94a06703b42fb8270a063022c108448d89763e1c246502d8b960f82804c13101a6066a7dbc12708693e160f18f8504d93e960cd8f3b81a6)) (q (ReplayFast.packedGroup 6 0xa47488029004a305463680030052008c021838300ce060464b809704062fd46168c550aea3b8460081cb02be0eea014c0290231025e0fc8c96805300a41c18c6d0006155c25485b10c46025c2ec85db017a195464f80c3830a0604134805b01f1025e005802918da000c3118577012e030c021806b0dca1d943718713070630ec259817f095206142fd8f451de6148c2b883fb0202033c1e78c6118fa1034455861b1905040663683090622089411f81bf181e309418088ab059a0db2061cc6d0b620e0c25984a90bfa03b41fd409782fe061406485d7018d00a61c18c6d0006155c0178015002600a42d886230aee152404b806d80da16c418484a1062e1a7c1ba409798da000c01485570b62188c75d85d88053010c03586e71d461b8475e8e4d0dc600bc1bb8c3b001631b4001855709660c6c2548311094212bc0618271020215f402f8ef30a4614ac2b68bd717d6302c01480970df21b3c0fc8d39021207b414489c305720b82061c02f00b6030a080c3830eaa41446ae40c39e8a3bcc2b68c3880db12cc25485fd01ea0fea005c00b1875007e125803c8017002c8348003003e15f40058005005e31b425984a9018609a41fd401f803e30b201ec5750e39007e005803d003e3d1462d403d98b60e7c630400b800a00bc00f800318da15ec01e800b076241742d38c70801715ec01a8033003e002c0068c6d0aae01b2061c00b001a155c18484a10b62188c2a485fd0c86176406185da80db25e40208c6d17ea305403685a70e1e1b846388c771c9a16c42a4863718fa15cc3c587b2807b000c01e8c2d020204ec0bc80010dce3a8c62a8005005e00d460a828d05cd05e625784a1000a00bc019843518da0c6c0bf831103fa1a5c21d886f04e21edc4bb894502360bac4b8413b800a00bc0198bf482030ec45d7403d985a00140178035182a00cc5fa80030732007c4bc8525087a15ec366871918fa300401f888d02121c3c3708c770dee3c8c09d81fd057e3152001c0670006094c634400398d231840808003038a1e3c01a81791876186401e83f5182a154463885650dd2164201ec619006a00cc1be8c6d182a2fd45ef8551007a01ac3718f270e261e6c0e085910526159c2b28c7718fa31c42d886370aba3b920bcc00100061e3c01a81c50146305461680410aa21b8c38981c10da60c94793879b0dc239340bc8d5b08a635ac5d68607042a0964130478f838a04041be8183030a1bbc4ba8a5100d61b847268c3b182a30b40d7878f003a01745ef4a518306061401d8041003a06bc6074975838a04041be86ef14a225d40354a519e4e1e6c61d8d5b185925d60208c2c838b04041be800300ce31b400f802500461bbc0e247b387ea2f7a0e2cc1517ea157c64b823f03b20a94107410180ce06048354003805e000c080805b12ea1ecc0e28bc7186233ec61c41c5805e040402d897500061ecc0e28e910ad600bc01d806b0dc239346b58a5104a23bcc61f4a518ad63bcc64941c5805e00ec6258bd3186e32a401081c492eb00bc080805b000625d45288c8d17a630dc0108f4494a3000c080897514a215a47488ef294a3000c017803b187e321c30c8a5092eb25d464c83a5190d29466468bcf190e00841d58a508c870c5c4558374862f12a41888317095e190c34486a6915716c434f86250bf91ece3d983a5073e32623d9cc8d0756321a37ccbdb1e2e3082080c709000700bc033806300ba000c106810112f5000e017806300ba018401d8c3b0df2000c5f483ab17c9000e3d983ab180a2f4461a8021012e093c00147b397a6301c61b886b0042025c001c0030dc2223237cc05d00c2018c01d86f917a6301c5f48c3710d622aa37cc03b00c6018402e87b3096612a437c83fe8f672f946028bd1186a00040108097049e1eca37cc01318da16c42af80150b02152402e806100c600ec30c8cfd17ba2f645e1856b004201ac3708f271c9a1e6c37c859117e2153c31b8bee99fb018c00086e11c9a3c746164c29986a093c5f247558eaa30a264bc035192d202e2ab880a994b06646034ca3829a05ca64bc55f047e075262cc0fb005d30762ab8cfe97930014016802e80d3060c0c28068938f12cc2548eb892fb12cc2548eb9005d22ae0108d19012e1ece00186e0857715cc3d941dd849e0aec6af8edf03b91bbe0c181850362018c00e452982fe12840c2800d2086033a1e0c485078103560c181851155000e0d686ef1c9a077c0ee80d50a5204cc0014453875615ac2294975873e4182440c4cb065e1a12437c06319f91cae71989508e3712cc2548eb68e2b12cc25483fe81130944395856e810b316c63483a118c901a629a8537003900be6308069011206c461d8183030a2f2401781ff03ee1c541be808500391c5663486190fe2316c60a85691a62154438d402f805e21bc38a87f1873a316a38ac86f005e022438a858303de092c5e485e503b6316c64b856900921fc2437cc3b005e022403481b10e2a160c0f7831b03060c240c2837d003a00c412086190bee21bc543402f805e1c5416d8c688e2b2f2461d8069011222044ba84b309520fe40fb81b10966060c254818503020df400e808107fe03e4125871492eb01a404481b10966060c254818512fa00c44ba497d98760224440906919fa092c5e4871598d23054638871520b234c24bac01d114b) (ReplayFast.packedGroup 6 0x1af407a49718a063972452c57711490aa61548b2492df369c0028ef8928b050c4b1491d80a2015413545f98bf201c4135436f86ae0dba48dc0f312c50f2e2e383cb0a9122b63648372915717ec75485870ddd22a63dc8e3f04a5229e32682ae914b15e4355488d871621de27c83f890d71f2c129483f80a2024c00380f88f3f14040d0879f1c8d20e602a8660902309c413585830feb015403847f189d6079a3efc4c707a21a123dec05f20710366281836501b11ede33386aa8f6703cc72347ab828e05ca3cfc13d01e5097610a825c8f370e2c1dd41c983920aca07ac5f301e91e3e0b281a08f170e2c1fe43e9893612ac1f44299861a0a62124c14304911aa602880928463170410a823081e703cc78740f589fe1aa2078c0f501e11e0e23f8174839b073409482b28ef71ab47f54765836e0ab2338cda7000a19c23aac05f03dd1c762818e4e8e371934158415182a2068206cc7ab00b6036238bc21306411c5618a8307055d1c3e08f801c8df30abc158803703a91bde48d891d0a9116e62e08ade87970f2c2dc46ef84da1b9c13846e59c5a1b940c946e780b601c2372c03301951b8e0c98e2d006619c2370c5330a5e19ba367c37f11491b3627f86a48d2f01540f54643813e088a2f7c1cd04890a6e14d83208bdb140c1b286aa8bab130c2e086848ae712ac1f045718b7e401a2b6c5ed0bde152229fc4f907fd14ae10d82428a470d3c7c644b383ba3f5a015c02b0e1d034617580d0803f0e7400f41e7869e3f32084c4e5021100a60148c6880f301e40f344a188263eda14cc33b0531116619c8f8e84c313bc13042538696094a229c4f31e9d112e2678f7c881b130c7ee4403866e2c8a1f3c33f1b010ed61ab879e86db05fc3c1429f866a0642036c55f00d9014e14f8052852f0cdc14b431789be3fb217ec2051ac9018e03187bc81a3140c06881011c9e15fc33742eb86ae40ea173c4f70906146a170c19302aa032a130c3510d31096e19e812d0c960ac212cc1e31e15094e2758eae83db161422c839683bb02e47ca41c5861e0c0c12141c1867606420c2c3c709b6175c1f341798d863a0209dc501023303ac723410988d6112a080c50306ca1a9a06ace470395030e18a83050386090a042c26d04e202647c8407d87fe369c02e83f880db00d411f81d880d30bf417d877a80a7043431d403d89aa0f1c52140238aba3d0a00fc04f04b5004e03084571789002e76981de8007000c5da800b0026014462c4013803e004c38d8bc90636060c25483110942061428c802306fa1bbc00e826b007a30ec6328bdf185a142c12788a6807b0c4418d826b02fe060403688a7107e0694408402398b631941cd8c608027002c0468bae80172f240c18185004600bc00581b1003a0df403481ff0fb9002e011802f00260e640c0800b1b4e22a401e400b80260e646368bc9004600bc0c28c3b0016060c03e837d076a31a4630801d0c321fd2011c07b0027007c18d84a9062212bc011802f00ae0154028805304d6117c009808501aa312c61f8bfd188e030c4d440d5803e008c017831100aa0c6c028826b010a004c02b886b018601e44b940c380da0e741d38c8a810b01e44b74013804600bc6368bf900ae004a011cbc9003e008c29f805700aa014403e80850aee2bea03ec1091875008e6368bc90232008c4e3809300d20df437782f9041501a6636800b003e021461d810118d1008e5e48ef718da06140bf80c70baa008a00fcc6d003e0df403e8bc900ae0ecc37780690a7e00bc06a80c30016168c04b40c380fa007c02b83b306fa2f2437781850306007406a802f18da14fc1cb8457018612cc25480fb07fe2fe45f48ca50302022c41c40c3805e2f2418d83110302162c04b80fb04d630ec5ef8c2d1802093c0cc883e812f024c0b6820a80fb000c5da40238016168a00fc023003e06040e580298fe23182011c02318d1007e01184b309520e6403e80291792025c6258c8d0276007c61b83fb096612a462c80c307f1007e09d81850302013c74e8be918b2007c07c413b80aa014461b8e9d17d104660bf8185047e031a04bc97d073212cc254809718763b24080410998b630b474e8bde820306140c18101003a318430c87f8820306040d887091b4e00f61258c5b185a013c01e4097896612a404b407d80520404017807700fa25ea080cc6d096612a4016800b012f03ec1fd406d9852310a014c3bd0047000c01183b71769008e6368bf920d1004e25984a900a2100a005c17f030a031c2e780c8800731b4001801307322fe4834837d00161bbc61d831b03060c440c2802300ba0fd46168c71003a09b412888ac8047004c1cc8c6d000615ec2ab905b0e29004e009802318b5004e005800300ce060c25484a1030a06041be86ef002600740d78c6103960ec463285190a1621dc010c2f90411004e009800318da0df400586ef187600ec010857b0aae188c1c785a2804331c4630817f030a18340108225019e0f3c616856f19f21c5a010c0891859004e6368003096612a40178ebb002601740148ee70fbd004e61d8023005e3aec01d8013002a31b40018557179e008403586e11c9a1c2402d8c310ade324c2d886230aee176403685488053002c61d802f0076005400186ef00c201747488097185a31540148c00812f31b410182db0e2900a60ee8bde8047)))) (q (q (ReplayFast.packedGroup 6 0x46480886c30d7a1ab4282838d1cea0f1c7bf8681036a14ec74c83b109f211fc36783f90e1e30621d8c489076218a410783bd1d6a0df438743b1878e18b41d8852107c11a06096847912f205bc15682b10b7604c40db8645142e1a044f28a3d149e29ac53e8a410656094c10a8bd28d031a043e0872313c60cbc51f8a3b042a08d250bca6d03361c1472286811d390e36198833b020e0bd41b5830d17ca04140738d2f2022141450b81250382077457d838d1d71285e198833b020e0bd41b5830d17ca041407380991a5e046480886c3019e285c29d8e991f8e368a7c7c82f1dc306944304e9d9456069453c4da3946a356e0d289ea8a7706d429d853d0e1e1c6a50bc33b020a0cc417a836b061a1b0c23480d3068a046435e86ad025a11e4242816f056204c43228a1714db139c27484e514d9285e0e58da31d3a14442028a171ab61ee4721819b14b1285e50b81a514b5356e7298d5a9d3b1e143c38e431c8a066c4f18e5314f10cee7c78e9d0bee189c19d82f51cae34bc37f8e851dc13f3627384e912d53c5e21482b09d3b3c5c19d85eb1d393f0625384b107fd3ede31383fc9f2313e422f4f8f9e2e3a427c6c061072d3d960078005018d3d862c48548879714fc1cb421f8a92087c1e54f459dbe33327a1c30d06060aba797c12502ed3c5e19d840e9e1f0f1c73b4f0d802e002406541b3835e06ca783c4df0d250cee17a833b0c4e34bc1808ee09dfb129c25883f89de713e43674ef18a42410a773c7eb080a1f9a771c3810a8a14f4335845c9dc3083c4bd4edf9dbe379a0d9c1b304853b7e1d28dca9da7157c2f04ecf8b76000a529c41b14a53b2625d84b913613b062028d949d730bd472b81251832148237cc64d0df13ade26f8e6f01320b822cdc59b1d3111962ae84650bc10b161a58fc105893a7672b8e9086770cec74e4eb595f605bc141815886770cec2908e569d5f06944b34ea9861e068219dc33b1d3b38e41ab8e9192ce3a2e0d289509cef136c1f0433b80ba0cec092818d1c720d5c1aa8da69cd313741f041f383e61172732c405136d398e5f280ce9c6702340824dab816e0072529c28314a5368e25e84bf0976285a216c4bd097626e2214c42d0851360627f85ed06ca116c0d04d6b82ee05d408f81589acb12f425f84b9143d357618186aa9ab7283c2028a149aa3023c082470f80661c3a1c6c5a1041e0e3474c4459a09631b2150c0310d510a6e150829a8187030c17b84589a730e5c29d841c9a330a0c08f81149a1710142464c1982ee05bc22b8488914f411c4de47b58a0a1ed229bc53b0a5e19320dac1af036a14da2a3ca6908d629820e1c1c3183114de2a38537114d34261cb83f89a0713a42464b71897a12ec25c8b7099ff139453449a98936045231bc2b10c6e1c6e4d4871a99fb13942464cfb89ca111a67cc0eb2079336e0088005025d32a62768137033532962a285350ca51c867f7872103cd327e0458104993303ac3d84c9385de0dca646cec10aee3c1a03ac0751dd9322e0f38e6d0ae1046628083570231321e0f18fde990739b43424aeb84fe2baa0f4c14903d20b62163c321058e09aa252c335094913f61ac84fc98fb158432744a189b21282179c2ed05e60a1a63bc1d90abe0f82638c60f1b5531a6091818c98cb05840d04c61802e004407c4c5b87ea0ee262cc33709493156098819a98970c9c2628e628d2f07ac34b805f02dd277e0bd817d13bd310e26e8123188511ce1998472988f0dcc17c8aba980308546004739826e0b0a27ec2f30e71054627e815092b70d5c4ad4c438182063a61fc39500c92e7e2aa81be928b03cc4a2801c8c7b161431e4b7585f23fca5a9c34906a22d4a575c215064a1b2a3d9c33508e5082e297855f04151e963d285b1184116e62dc8b7915de170c5cf45b98f6616fc2dc47b396ea2baa1b6c50102fe399426e836d078e397c3d94c3b86820c8261cc4d5087130de320841b050d0a5613f82948bd712642f5469d86961a741624c35a07619b25eecbdd16a130c63648fae985b0d4c7ed4c29865215c236cc6d90819309601680c8984314bc2fe4c1586ae39a238bc7170e7d303e14282d698170ccc1b847b78c8a1a4a1afc35f0f6d301e2bd85488b97136c2e58fe8980b0c1416b4265882e1054143409f84ca027a600c3470bd213ac7714bfd860e0daa0a2c1451ea50b0e1a5865f0586094a548c55d15212fd6120855f17e92fe601a855b03ad2fd601881d697e315642d2853b0c9d2fbe2be86e68f8f132c08d87c697d7091c1218be9806a336a5f2c03500660ab25efcb5117462f7632f8b9297b70d540bc4bd982b205ba5ebc5a104212f4e390823497a3003c00280ca8c97006400680c6867b0cf432584d70d250e362cc838d07792f3e19d8bc697932bec01882ac978f04944e18f94978b0f5c6d18fea96eb17145ba4bc38a0603dc5dac3c71d152ebe80b826e975b06cc0d8826c964713ec3554afb855a26a40ea4adf9e2608d2539c55f0bb529462ab85a5148714e42ed45f98b6e017c13545b78bf209c2154c2a9062d027e04f85b6938f106c25a47b38a0239743d94639856226a431c864c938726a46a882ac93530ab42b082b08417082c10880551d31072609481c881eb0d6407a497d86b21af480d497989aa0f824bbc5011c9d25d61ab8e3892e70d341a78a7281eb) (q (ReplayFast.packedGroup 6 0x30f465981a7054a14bc0e8822504ee092c7758f6f185e00ec0f7404980923dba021cc3d035a000404a8bf71a6a00dc0448043044a08bc38f8c6e835b164c04480010cfa19dc0d7855b0b3231bc55085d8808731e46318c6b0ad218640218f72812b164c04480010cfa19dc0d7809518de157c2f085d9044a30f45508c6b0bfe2a8c13d4095822e318c2c98089000219f433d86770cf206bc2dd859918d615a42a6860f0b221e4c04a887115562a7c55385c5150618b40e78a731dca31fc0d68c2e839f0224000849f0cee12b42b081cf08721ebc63c40958b3231ac2b4808918c60e0c00083bd0b7a14bc2b0865b18fe0b8c04a8c2e85c731e4635854d0c1e16443cc8ea30e921fd462b82b905220b8a32dc59918d615342b4808918c6183c2c887930b260e0c00084b1094e19dc33c81ad152a30bc21783fa8b7b1664635854d0ad20224631860f0b221e4c2c980010cfa19ec33b8679189a31fc54a81ad185e21f477241ad9d7a39341bb81ad1e7e306432d865f0f1a2b1c2de8ab0989b1664635854d18c619f433d81af189a15242c3857f185e007c6394c4d800221f22ccc089000206bc2ad8599070619f433d88710a9215dc77e45998ab6318c000867d0cf606bc2cc861318792f563138efc8b33166455e4aa18cfa19ec55485998b322a825dec5bd1c6d2a8643e8548952b0e0c77e4a739d7a19f433d88710a92161c7758c2e8f5f2aac55086471529069e01b8d068113069c04486e9976e0e7c63140898112317a31ecbb9192a3104648859580823eb22c9c0010962127c1f18c9707c108067668bbd074a32220d3c089034e05b465941a798be318c1cd8c6681130e640448bb70402000418983191e5e058c0b681a71efd08060fc8c6a811307e42c940478c12011c04441f9835e156c60341a788762f5403140018402069c0fc8001176e164e7c08c6a8087415c3cb40018002010c6448001188a06bc0d38be70abe00042c981f91936327430885948003164c02181a703f206bc000856117ce323c620854b8c321652000c593034e07e40d7863d0f5e1ba45f3854b187a184c0008f271aae31aa374c7af0b7618f42c98043034e07e464786e918811ebe539863d0b2631342af8c4f0dd31ba43d74c4d8086069c0d78c5f17cf19f433d837d1ec129ce02181a703f219f433d81af191e329c1be858917cd18f62c98043034e07e433e867b035e158c539863d191e329c1be8be78abe152231ec1a703f2164c5398595008619f4258831f094e127c0d78be70c32159c6208c53189e0df42af863c97cf010c0d381f90cf631346478ca70c1a0df42af9065195529ce3a686130c1e31323a6cc6b0b2b1ba42ca459384022eda021c201176e069c0fc8c6b074a15a4021874c834f069c617456f8cf619e42b741a78402069c5db456f8b0a115433442a7847e29ca0d3c1a71c9a1e4c7e38cb318fa153c7c0856b0b2230f430c8c62834f01047e381a707560e946228f1d0ade328464483f517cd069e659867b0cee0a9c7e3859300823f1c61e87930ade3c746398be307ea069c62f45938a9e164a63ec67b0cee0a9a035c5911eda01aa153c2a718f93f1e659820318d53eb63028088812b15d4027867b0cf219a404a866a980f19f433d837d180d3e061d58c629eff300c617843118ad3cbe63383a718c52c061288b009e2f318c1ce8c5e84030804659c30b06260daa3d7c7af1ee632ca2a7c54f18f11a3e19b868e9de701540fd80928017013c00541bf845a06fa127c047049e002a774d05904f53b8e80d812e9d733ae44e785c513693ae62e185c113713ad619a818c9cc715dc2c1820c801715ac0054dc5899e3c526b5c1a10395359e27b835703412fb61e38bec97d30a9c5f44d1d8c1a022266dc04f011132a605d83e480d701040354c198aea3ba25f2c28f1bc12f4e6b88dc5175b0a4c68e49ad935a10144da4a8b99b6409a4d2c40b134929f62e18a8a82a30d5c0a8468f8d8a1a3a529c373149f0d643644a418666165a324c4bf12a117462e886490d251d1e33a82150e8e079a2e4c40d0c8e172251ec05b20a5270e1a8819a87970f2c1fe414585de05121b7c3491951072617b81c886370cd41b742e7899a0b9a184c31b000616ec1848246920300946b848dd89de359a387c4d1201902165d680848df30ce47d643f180c240521c6c5350b510cee075810486030d3c42041b588ae3e320d9c2f5071a23740da862506760c041fa83f701c2039c07586bd067206cc2cb899d0df205da0dac3011e5e0cec1c6830111ba0fd41fb80e101ce03ac31286bd07e239440bb8129019e3c3c1988597036a1be66b58ee30e1d0fc6083833a86030e3431388dd07e20bdc1078d2f060118e618182d687e30bd446e838d07ee0fc419d80e101ce189428286f9067206cc0ee86c31c7226741868311062602f448084e11cba1c3c31c490186260c44186812d1e2d1be61c688dd07e20cec07080e70c4a0cc43618e39020e0c345f28bc71386398c4bc811f036a00742a285350df12376082833a91b3240446e846b11b1285e0078005019d2406237847112011a060d88f808a77283c2378a228763047c529438d86760cc436182f50232041c69781050132039c1c68e5102ee35ac0da8ef30e1d0e36198833b020e0bd41b5830d17ca041407380d3068a0c3c04c80a31a5e) (ReplayFast.packedGroup 6 0x17f43ba829d005e24845f3842b0a7a14d43eb833520561692215cbe701da072c1db8104805f0a74490853d0a8617f45f3802f0fb60df41fbcaa3039500be01786f70a8614d42ec86c91c221d2449c429d805e1bdc49081f10d9237920f8c40b080a23d2017c5430a7a00bc14e85fd07ee12a433b842b068204142d781f11f1110ae0178499053a0b1c1fb800d0032033c08142c78a8614d41a18fa30bba22c4349429d8a7a150c2fe802f093213cc49083f7095219dc00d854500321fac1a18b250dca086c1aa8f89058e0c8414e8286805f19dc29e85430bfa0df41bf83fb128203b40178e5d09a21fac490442986fe0e042158429153d08061008c6a98431b2476c40c586fe137406283e297cf0df41bf850101ee0fea3f6c4e720161fb4412477597ce1dd260cc5430a6a0dfc32583e307ca1fe626d85da8fd7150c29e85fd03461f5a3edc7eb0ff11f5e3eb81a50fb52f9e1be8be697ef0cd41b54be7877614f429a837d077202442d24b0786fa0ef2570c3590d723a023f5c4090fd5217642e81a5105126b627f837d002a0dfc00c8ec307f126963fc840b0fcd25c64d68409134923164628ddb074b0e9466548eb86fa3752462c37d1b9122c672b8191194919be0808e4f0cdd228e0c08970909712f425d88fc8e6705fc26e8e5c8ad30e0461c42e186fa0dfc27f8568855312fc25d882085471b0c18b86451f7217342e584df068614d42a28019164a152c170811702f20dcc3d98f69068a0d4c16f82a90546153c3cb888b114623ac46288b110960c9410a867504fe05f439949718cf225c2346c3410b9a1a32397c4db0e5d2aae1bf84dd01760f8a329c5350a8a193c32984d7154f1b0c2e69020832b0d0c0ca428186620a02337c53d0a8a19bc3358aa586ca40ea551c08d07792a8626e8b06953f135c21c471b861a1c6a54cc2f506e52a56046817694e7135c21a49418cee05fc26f8e5c85030a0417482b0903b207446b80a5111524d646b840911bd0ad615a816b055d209675585108f2f0df42de472f86fe40b22c6c58d0f2e1cbc28f458d8f2e14f429a85a3126a13cc3cb85430a6a0df400a800d06fe006475983bb07f61b3c28f84d109a6133c2f286ad0bb2032441280f90bf629cc2c68941100129ce29a800d048a2a64102c20503ad25063f989410f7238fc3ed900b100925064408feb101d20960d1851f0d9e14f42a186bf0bf9206641b8809104a3ffc40c49358f2e14f429a837d0b46169404783ba85c70b8c0e5402f802a003477b802e92531afc28f492582fe134c2b0488f98da39723a4c74912591fce3f988f50b8a22523f9c5bf0b82223a3cbc54f06fa0ee4472478d89e2117a3bac54f11c91a3e1998f508b5f0d54765454f8b5e1e341cc853d0a6a16a41be868f1b9216bc2a78399040e364c3cb87750a1637443f9860d1ab21fe23cbc08b0a9d1dd629a86ed06e51a3e347854f126a1dd2347c3990a7a14d42d485af07361a3c3148ddd0c4e377c2ff854f1b2a08140ff87971b0e08b466d479d840e16a20dfc553037d1e361be878d1b9a0e9c6e4478d87420e6c6ed45af8a9e1e74492878d03fe365c6c48929128217fc3c686270c5237ac2d78de892831e742a789250f1a24d6103837292532494347878c8f4709443d1492586fa372a3d7cf431c751e761be8dcb073214f429a85a90f191e6607d83ca8f2f0df47188d708f270ccc7b4478d9bb20e746f3477587320e3629e838c8ea33b7c1d183ad1b991d361d08cce8a9f153c3a646f78a8614f429a85450ea21bdc49286af12511d463a886b30d6224c23a8c9350d6a25023a6cccd06fa37641cf8dca8e9316fc47c473d86c2391a397c6270d9d1c7e26790428d9f13cc36746eb89e612d2347c3990cb714f429a85a28a9f153c1be8cc90736332a2f9c4cb1f8622022dec08d077516661be904c8b2714542898e5c8b230df41bf850101d60fea2b5c56b1279163604687ea8ad70df41bf88f9081213fc49685698be60fe22b0c67909ea39722a7c37d07520e8c6e4454d8aa216422a5c3351db10b8e27b851a854b0cb42e084bd0d0909de7ac8c34845f015407d81610ea22eea0fcc1a5144d07463ba8510839f133428c41a786e60dac19b86c8811316c461085d8807713443474001834e07e46358c630076183c0d381f9000202243a6406b8ad61864035403b8076069c00081f9194e318c044854b189d00ee0d781a70abe2f9c0fc8001011231ac0e78c3d185e010439e4001807600040fc8c5e800300040d3c03b18bd00060008c6b034e073e1be867d0cf606bc6378c730abe16042a441a798c6164c04481af0c0e31bc2af81a717ce30f41128c2f04a22a92000c1cf176e31ac04484a7062631cc0e88c63011200046178c3d0c1e153412783f517c500060d7867b0cfa0df42c085490ac2319c63c8c630c1e153402b8089000210ec15c8cb30dd61e746018c7f0ace18d4221858c83a30ecc1fa80d4839f2edc63185e50b76164c0448001035e00c46358c3d0c5a153402b86030bca0df418e830b0626127c0d681cf04e22f8c437824f185d073e07d80991df2007408e8e2c835b16ec18e830b048e2f2c1e8822f15c1069e33e86771da502562df85c115c5010e2588f02807702240008c63012a2fdc69a81ad18d615a42a780431796325c637860f0b221e4c3cb8ebd0e5e))) (q (q (ReplayFast.packedGroup 6 0x6406785e10ffe00a404989210d8e163429e8535020e0dcc31983b70f390c0601480930d822482154c37d06fe3b72062c87310fe17144364093805217dc01482a9018a14243eb80930a12006400680c905521ab42b083570a02302c0d0850d07f60ee418043fb8d5a05941b943018a9e207467842a98a12158425484e70126179418082a90fae140472786a30d361f443c0851108d2153c3f383b986ae00a41be83b90776189c6328372860317940498561095200a427382a3066a0a7c425830106ae0bac4bb86d900520df423488d90772189c1b84301812600a4151884b053e17942b084a90a12139c1be801506fe006418080f90fa20fec3c084f90a221fb42a346d98a221e1471f869b0d470d3c1a588a08b230d5c0bc4301a0160c0434d450990fa1644014859901161424350c6ad1c9114262b085090395192e1778f888ac31ffc2c888610ac210140e587ff0c9612143cb464b8a1e12a42f2900b0f9639140d28561080a072c3ff802905c20df4046879708fe0ef43138623020e0414069864b1f72324c40c464b92723fac41780b911263fac2068a991105158628784a9012600a42f28545109e402c0d287cb104239141518335032223f4477840d11660bd471c81250e35031617082a3018914a61868e388a1300a446286271bc910a61998f47181502ee0eb8242812702ec214802906fe024c3508e68812700a4397802905c210a441786a30a12069400a800d20860f9436c86270ac20e64462864b0a52024a325c08b0c95158601486d90c4e10a441786a307ca410c284837d0ac21f7455188708ac31584325c7d70c961b961998c148ac3069401482e10a5314a427385608db310a46f246a38d4200a2284c42900521424350c6251bc914261bf8978885300a41bf872f08520f844bc8e6907ca02ec41787ff0a12158601482e10932069429480a30bca0df42b085910dfe214c42080fb069e1a6c3e586fd189621140d98a988cdf03a439e456186aa40442b0886510a6211436c8c4a8ac303a47234529823221a2214c429017700a439780bb095300a4170893c885312a421480290b9e16ec39782e10bca14a455584dd100a20042b087cb1c8a12f43428329065a395c441456189ce00a42f2900b0d360d3c2fb88408a5320dc419880f101212f419684e19906402a254c429005218942e785bb0e5e1ecc01482e10bca20dc419880f09ce1ac425e832d0bee1a1440a87b9069e3ef2214c0290c4a16ec39782e10bca3b8421484a9110214243dc8e3f09c2201434d837306960bbc3f144e18b223b82254c591100110a639782e1018b24f405dc6b1127100be82185bb09c6000c72e4029885200bc33c8775018a13d401481810b2619ba014c0290ac2133433c85930d6e12a438f84f5124a151424381cb06b2283435380bb066613844148931112a23d4483900f1171138620388f8805314f429a837d090e168c01481ca8953150c29a85bb0bb2133c0018560818b00bc570802f124210a433c80c50d461a8425487330fb607c464c87eb039512a6294802f1242031435086a308521dd425484e1183204647c744e1924219e427087db03e2326424281ca8953248429e853506661b943ed81f1193212a40e546e594aa1ffa294c02f018a1a8c3ba85430a6a176c2ec85290ad704643ff4529866626b405e836b07ef05b408340c59242150c29a83f70ad6176c06285d887ef00bc49084290a7a14d41be852902322174724840b0b4a0fda2b5c429005e1a541bf8e690ad510a6372802f0a8614d442b842918b2176a215c5430a6a1fe42ee4429805e215c1ac8e810dee10a4490889b0232215c372842b10ba1fcc708442990ae10a437b802f06b21b942a185350036003400c8ee31f42176c78a84cf019e223a44dc85708521bdc372802f0a8614d444d88a3052e25042ee48a3805e1bdc42b85298a52248244dc64b0a5224844d68359001a006c77185430a6a176c45184cf111f11646798d27031220ba42bc6f7005e1afc490885710ba0464447485790ae223e372802f0d7219e437b84290d421afc60c84e18a8614d42ed84e108b2223a42bc6e50dee04642a18535005e1ae42ed86bf124237743f9c7f3034a203c2e088328fe720f42e0886488531bdc01786e50cf21dd42a1853506fe24b421486ad0d7e1ae42ed87ff02321fcc72e8c6d07c211623f9c92108d213543f9880f1012208468188328fe7135449087f3034a21923f9c92108d2069423c883d109e33f442b44598fe624c444d85c311f910a6496802f0cf21dd422c842909ae3b3c81049418c963a7a294c54501a21f5a22cc6e50a8614d42ed8459099a24842158de488b31b94496802f0cf239741bf89790a52116447c492d89fe00ba458c16b08711fae29e853506fa02341de85a50e930be45fb46f7805e00642a186e50cf205fc1ac83350dee0c842fd82228def00bc19a83590e9110ae21586f712611d2600d85450b2e38e414346f78d6a24b2372c7ff0b221b92179c2f306411b9601787ff0eea14f429a833306b21b942d181cb06d605b446246e586b20ccc29e853509530dac04682f90b4a2c1a215c6b5127102ee23e8cb91e7100be017853d0a8617f43ff8be706fa0dfc07686ff07f60f8c27980bb053b3e3c490402f8a7a150c2fe837d06fe00bc27983fb01da1ffa017c53d0a86) (ReplayFast.packedGroup 6 0x3cbc2b78c7f0ace18d42c7889715ea2ef45714043990a000418e830b008615f40fe85ab1016090c0258a3d187a000460b8c6f045a12c42538fe512d9012e642804303fa16ac3138fc08087321433e831d062619e4021804b0af60fd4313826b0bf9012e0258c3d063a0c4c1368c73185e0944549404b8096129c24f86770cf2081c1c0838d040e31246228c511766313c1d4860311c20dfc5b2404b80020c74189856f0e32012c103826d070e30ac6098c5317fe0aec5d9438786320c4c38c82dd070e30bc1dc8399196a0edc5e043b98e3230345d883b7804a169a1ccc399177e0aee01282ba87330b04580438786320c4c16e8001184635c46088c2717f6094430682c1113e2bfc1bfc59d180d012e2b7831906261c6416e857b00020c74185880b0dde090c61e8c1706320c4c16e8c2f070e0dfc02582c11bf232d41168fac86ff30341bf8c08870f2a345408251070d0e360008c2f18de2edc60b8c73045a1652021cc85071a2f5410380430cfa12c4253867907f215dc2fe86e90346072a1c6cbd50b550e1e0008c23045a32c21c0c6290a321b22021cc330cfa19dc6448381040e2ee462080410086155c31486ed0bb632541128d1c808732246208001183619f418e830b0cf2090c6488613045a18f431385770bfa26140768042870330cc0008c1b063a0c2c18985ab1882189c314826d192a090c648837f84a208b453f437d8a5e19a2180c10f1cbe0c0c71642e986b22c8a170c00d015a36aa163c00d016635ea15ac0e9207d0a763b5875c84e3139c100c40b003320940f34015893e129c28e400d8402248413881a5105e1ffc00a80190a8614d400642718ad62182137c32f0315003605c8e751f46176400c8535001a267412282f905ea075a0fbc503028903161a980c483e30ba475241d589ce079a049c3550f75005600a87fe80530ccc815401580320ccc014853d0b2e00541aa821b20561bba00ac2e10a7a151400c83330b2e19ac0ea801507023a640f8835705d630541b58e390126194c0fb849904de0ad4458843284df00642ff822500520df47008e271b22336c6de41f78f1e153c3cb887083e30064014837d03e214841f341d5803200a42e686c30c5d051635c869081f31ac47f540c585d23402017c34f0e8d006e076826e803314f429a837d0036005400685450032031407c83990ffe39d404683bb08fe121401785cb05c21664326866903aa09c40f881f70d020514049829d056b24e445e864712150a76014837d1b2236f471389491c0109c61988529056907c6100829c805f0df406280290a8614d40f880f90ffe02341be83bb0a7a14d41de85a5020a034c72486ad018a0b1c051847f1cea0ee4100892106fe136c19b8e770d7240ac2cb8c150b7600bc42e830104e2069441e430190ba09c419581a510d21c844204271906e20542f4881883ef03a46a88357005214f4074827112c609bc1838d3706d507c62ed8ef081f3239406280f903ee196c0f888c483ef153c06280f903ee30640b4838683ef07dc06242c786fe0f8c21583e483ef00a429e837d002a0dfc3cc877683e30804490802906fa26942058e751ef2217207cc0c500520df477880c503ee16ec100892111ca03e4001854f05c203142e583b9005214f429a801506fe15141ef8e5d079613e407d81f1036618a424486690c9e0c042b4809302d6057c151c353180a165a0fbc02906fa1dda07cc0f9018a00a41be800d0032031c3bb40f9818a23941bf8aab066a13742a780290a7a0df400a80191c5a3de41e580f902d63bba0f8c0290a7a14d43188e490b5103161008921018a07dc0f883fb1dce0dfc014837d07f213e40068019071a23942a78489206e0a7c06741f183e224d20fbc1f71bba150c29a85e10bba3fcc17c80c5071a150c29a82a307f61772151cddd03ef0a8c6ed85bb005207dc308860083ef12a415180c5005216ec1db845907ee23146ed820112420df447a8ec1058e35c40fb8d8d1bbe37246c3804f0f4512a615180290b760edc22c8ddb0a6a00340ea8d71058e180443c44598d8618aa1dbc2a307f61162151c5bb018a08044908029095218bc35686c3076e153c23482a28953031432d43f79116235c2e188de858f08b43088894854700a41be837f127223e444c848d09c60fe2065c5c30a4503161be80290a4212a4065833506fe0fe427f888d07ee150c29e85350a8a0b1c2cc82a30cd217842cb8093018a37e2163c75304020b1c0b588ac8953032c0068019019e10a6046810681970df4014837f07f21404290800d0032032c10089211ce61f5a1fdc0290a8614d4318862d0d8617821fbc37d04022484014837f07f214841fe85010f2e1f5c19a86e2877300a41be8efc876f235c44585c511cd0c0647588c5073e0e7466742a9873a0eac664420180521b3a049c8cf127a197c48a40298052024c490858d090e2392014c3010552024c49084d302fe1634014837d0c4e164c185820102d238b2180c09312423fec154c09312420aa426780290e3e189478a42a98052024c49086c70a7a005400c83011f5e302c1ab83531d320aa407c83b701f60ee4319823f041a21f21dcc3010126248401486c706e6163429e85350c4610a410184870b510ede00a80190052024c49086c71f5e302c1ab82a901f20dcc1fb858c86030c042a18535001a)) (q (ReplayFast.packedGroup 6 0x1f043af83da8cfb1b1c605448190be120426884b2889b0dec1bb865f0899193e1c58f5b1119138e277893a8903121c3438937090e3c04279864f0d22138c3518673090e05f41bd83790a32120425b84d30ef21d0434087b90f9619f4194832f102e209c41a901103ce204a33ec67d0ae22412351c4871251138e243851f0d7e121c2718519093a126c27684ef0a3e24641c58f19111a099c22f80ed029a3cca348c64f090e13cc75984810a3e12dc269869109de1afc40146918ce605f41bd83790ef21ee434087d5065e15c43fb468191da207c197867d8ce60dec1bc84c30ef21ee432d4661920a049c413465b925615c447b46538cce118a07fc08d01fd193e2438fd08c9b132c263881e8c7b16fc440462b8b7e17ca2f0cf1f092d1776322803a8bb70de41bd87408baf2d7c2388b848ba3017429245c989a21a4a2e3c11d058d16c659c8b870c8e2e822d4c35b05da3e12185c4e709d22992180c501078e1374079830106260c2c0d0800d1c590c060bf830109690db619a836c8b4f0d0c75b40a786b20cdc26d80a683270cfc0c9456789e63dda010c0210acd029e01080a68a8b00842a24549804215222a6c0210a990946010825080f7008403d40598042016204bc021012d0e060108380858f008416342e180420b82006c02100190546010815083f700840fd422f804208ba115c021045508160108204837b00840de40f1804203c2079c02101e506b601081ac82af00840ab40f7804203da00ec0210039063e0c6818f0606166624c81a08b2b134c28c43b387661bfa2c9c34f1c95073e24181ce8b1f38fc0ea458d897a3e1c206458384fe1b2a295c1c70a5515fe01b843680471a24011456f8a82177220ac41517d915b62e28bc48ad70d0c783456985de19b2125c19f033a12641254567830603dc1844565822e062a124c46b049115861ad8c86846309d411841d58d6607521dcc363077107c61a981f08aa7136c2e8455189de270a018c55b00610a9635a82a48a9f0cdc387429b864a300210fc363115507ee0fd821e8417155c1054231865a08c2000c0010535153601e870903060e541708eba8a9313ec2a2c33706b2029a2a1c41308ee0dfa0a2c13106fd029e35c80a7028914f61a085d71ecd14d633b8c3a8a130d6477d44b3890e3aca258c27f0e7112a66b486548947121c28f447b88f63aca24fc47d0f55116635882528857028c62543fb839e133425143f7826211221f0c4e70d35065626f8194849b38fc39f824d0d350f7e35781e684c7085475f41af84c63a82010c1af004221ea0d8c0e904d506be43d808b0ff500860d881af00410b0e09882c287970c0c16943b98bea1aaa1dbceb912fe26142df8988876b10ec04940c98e9a3322007c00f000a03221ccc4f907161952139c27307a90e360758962870f0d84074819c814f029c3534381866a134c65e8e2d1ace09441da436d86ae0db21bfc38b1f210dd627a86bf06b21a9a18ec0ed193d0c6604581768577134c7d3407b810e01ec00e4251813200cc006424f9c8e092e1818192814f15fc73c85b1014d025e2d88581012d092620884e50891016609f814905c10036006805882a300340a8421f801a087a117c00d128908ae0068248840b003448d41fb801a15b20dec00d0f3d03c600680f081e700340794085801a02120d6c00d0b8d055e0068e9281ef00347e540db801a12ca06ac00d1de9029e0068374812f00342a4401d801a0072024c39d0ec60122018c031040901ae208804b89861722023c66105ae07aa021ce6d04c100960128043159e16fc56840438b8a17045944025965a2b542e18b3e8017002c659401f8afa07fc3fa400b987a010c6358c630096010c64286190002305c2a8800b044a08ac5e5801f185e011c5db83ab004a01aa023cc2f0002305c2a8830b093e00b4023824f17c603ec78881671c59011e0168c2f00023c5c7978057012e03ec4d58be2803f000460b800b04562f2c00f8bb7005a07ec779816d1e5e08ba00fc001182e18642538313075634b462f8063039603540ab80f71d09002e0008c170c32002c5db83ab004a2d74369400b863a0c2c00080db0482305c2a88619094e0c4c016800b18e6029c617801f18be015c023809702c23cbc6b5404781f6011c5f140a7801a00b418c84ad0362059c02a8ef302c204547e5400b801a0c741858001048200b42568625035a002c2c181fb1a6e059c02a8ef30156029a0d6c67d094e0c4c33b86790bfa02242c08655017a01446328da6801730bc0008c170aa20c74189824b04d60fd462f8f170015036e30c80db176e06b40b68f2e835b0c741898adb150618940fd8c73185e09b41288ac881b7000460b83ab004a2b6c36986250e2631cc3ca85650a99012e0218001063a0c2c1218c1718de08b456e804b0a5e31ac0008c1718de08b46318619093e12c41f0831d0616090c253831307563c5c7978bb70ade06d463f81a11806159c06d8be307ea3c9431681ac81b7066451780db03f630ba025cc6b0002305c637822d0aa6318c30c849f09620f8418e830b048619ec33b82bb009631e432782891dd206f215dc00d18d6000460b8c6f045a154c6318619093e12c41f0831d0616090c33e867b15b22b6c4438a8307a218b42a48e6317963b947928c2f049e2f8a025c001182e154c0d586771e2e) (ReplayFast.packedGroup 6 0x66402e8be0818b13b40be837b06f219cc2368e5703ba12dc3bc86f70d221ee432b8131026e031454c88c70ef62212236c67f0ce613b40be84fd16e21a4409b851708da22ea28bd029119113f6033890308da22da266ce750ff9037607180dc898b40fc0a980dd81ba007224bc35703791206261871e88db19cc1bd83790986191c2f0446186f60de425c86d882a7038c0a942ff89ca0dec1bb8cfb0dee1b6c17f8b60889b2434358890e87ef17141ed42e789ae1512171c3570b321d4a15dc4b906f639bc75a8863022e1ac42118f750a210a06033891e830f0adc7378b2504a21ec2033c46100ce0a040c38919200a208a0c3c2bb0502019c0c3849705ce0b8c41a84d319861d4c05181170ec60ebe1bd83790c550b8e80284970d6e0a040c382e70902206c4188dc501ea207c41385bf0da6191c506881685770a04033818705ce120423482e308da23a415d881a85c70a04033818708c2246415d882285030b9c23084810502236c384828108c2019c48c86b7122e0b9c2628187092e0dec1bc8dc501ea23c448885bf07a621d43ae84fd0ed622d408d84228503019c14082e3075e13b41fb813711a60d4c09882e7098a05ec0c382ef19724094182893f0e9a0b5a1fbc2e7098a05ec1bd837708921a443b886730ed224fc2ee8420875f13b417384c502f60dec1bb86b706ea195c22386f70ee219cc3b48423141a046c45f42e385ce120423688e285031204171828110910b8e1738067030e125c14088670d6e218c6e280f5109a216c2df86d30c8e2834421428180ce0a0408c880285031204397849706ee3722033c2e706f619d43bb84eb05c605ec26284cd0ece019c1d7846d0e8e1bdc21184210262197c08b811b0c8a359c423828110850ebe27586750bb61dc424088491ace04c42268f591185019e240819703960b8c3bb82e7098a05ec26687670eae125c1bd837708da0ebc3a3842300ce04c408b811b02de0bd445d42e3830e371428b877709d6061c24b82e709020b8c36583f711aa207c23684d307021b8a1fbc5170eee13ac173848106f61cf40be87430eb21d743b7876b07ee134c1c087531092045c236842287ef0b9c240837b06ee206c403846d07ee359a3a1c187092e0de41e983d50b8a028c661880d08e6201a39ec5170eee061c24b8379099a1d641e983d50b7617140518cc3101a0ccc4af8c0a8d970de447d883119860e04051886307aa05f4266875885c71ddc0c3849705ce120426886cb08d211b417146cb8076191414b85bb09d60b9c1bd837706f210843b3876d0ede13343af844902fa0f4c0988d671099145e0c382e70982371447b418788c2244c0c3882d0e8613ac33a86c70d8a1ab4173817b098a1b2c26685db119a1ee43e5893712560f7c3a588af0c96225a0c3c6bf030e134c1c08753022e24ec3bb851705ce1dd4261867309020dec1bc88e310be11b40be86d8892f0b9c24b84c30e7a1dd636289368e7b125c25b8f14892f125c35f893b0d8e1b14356846112260b9c23084810e7a1c24471473d89d619d4173848111c624dc495871f080e22ec3fe88f71cea1cf43a386f70d9604c432b80c51199125e24088e3092e3c52371c2e706f60ddc3a98335022e32e421187670ede1334223817d0cbe211a24bc51f08d2125c371474d8ce6195c37b46e3899e1b8c269873d09a2147c234874d11fe23ec1ba86730cae1bdc3f484ed0c991d3626786e309a61cf4268851f08d2101c49d837506b203d432b892f0fee04ec339885b09da1bda371c461123223c420380f51221125e269873d08c2125c27584ef0e9a215224bc775026220b4173837b06f219d424b876b0846046c3bb86f70cae118437180c511751dde23089128eeb11843a38912899b0dec1bc867509d61de2173c2e71212133449d47639b8a23fa266c4cd1ed51bde1bd83770ded1d0e35f893a85cf0b9c32dc29f12110b9e173882c8a2f118427584ef10460e0442a44e389e6146a173c2e70d2a242427184cd0906145c0bd867506f60de435686c50d8e24dc265832f0e861f0c780865a85cf11846b38f590262242448988cd05ce13ac22686ad0db61f34129474d82321fba3a3c67509d61a42326c119109918ae260829d87aa0a74211446188fa11822f9c29f11d91186278859508c1138e271885e898f0de42638fc31fd511862788f0108c217cc49488ff106a18ac28d893e8c57120447484071fa218aa2f9c51f0d8e1afc499446188c2147c363892a88c313c4780864d0e7a11843a3451b89a21b1428d44619e02120423087fd0232400428f884d0396218c35685f288c319d427785db0f961c141a884ef09e23acc28f849b0d5a1a6480586570bca11848048d608e8f1cf433a848106f60de440d881f0faa101c08c9001100e20c427785bf1a191cf60bd817d0faa0464403464d896e146c362864d1062132447d469186f60ddc3484733914a168a397c7b107ea360238fc37b0e371034387c6471d8d1c2623689128def176c69946e9964a24da371c91309d61a5433a837b06ee0de433688cd0cbe111c3b88c7b0e811b6666e84228da70dec1bc84c108da0f4c14e84208d9f047411746cb8cea0dec1bc84eb1e5a094a315c3790c5517ce2df8379080e17ca353c85f19321ff2133c38b04cd1a8e24d837e89031ff408c84808d23176c3b884488d03))))) (q (q (q (ReplayFast.packedGroup 6 0x259c1a6836d03262c9408e8e6f015e00740a5829f1c6a3ea414084e91d9227340ea87d1072a1e042888469114e05147c8846300f60bbc20c83d50cd5064e4ca829f137a064c211842713a90b9617289b6884f0d643a4897a8847266c4e9840d0f72163c4e64193853e26f44ca82eb12ce0d343c9819313aa274c1758967069a13a471a899b081a1ee471f81271cca072a093c47f024d064e4ea899b0846274a0a2c19306da0bac38387811d5a072c0a280af084d064e0a0811d02e505161b68eb50326047424d849d084e087405080d3028a066a223ce57168e049417a83b11f2a126c24c80af003a052c0b7805708ce14a431b442788fe007403d8b6c8847139c206858d0f7211a42388e3f024e072a20fc41f13ae1ad44e8441f8d621acc4e741bb87ea18b20dccb2506e613cc0b5851a80a7014c2da856b0a6615ba05fc0bf0039019e0dc81bb00cd0f562bc83be875f0be455c439985f23562077c21b01dd0e462998f5c86f7121c7e943799e261e4217fce6d0819087e59a8647170903be2fd821f0125019e17f80668163140462184dd01de258c058824e837b0d5c1b681bc86ef04940b9436d824602fc75a40c7818e3a7a18dc4a908a5019e033877c8603019c29642ff80ce1b52164c3550666086c1648f8885f71afc6e241f7865a1752080c3650cee060419b81f70d72034404f8f4d02010aee1a982ed17ed0a0626f8aa6831f0d5c33b850106da169c72340b1816208aa0a8c6bf1d0d0376363854a80d30b1c634406780ce0a040d2885f02321ff2033c06700d2247a062c41307320f1c74682510da101a64168069126e03740628151121103e607c85a482a30aec26f8e730ea611a423888e30ffa02342e3814787220eea060c0b10182007207cc5590aae15aa071c3951f2103760348fe7126d01a606280dd053e0544283850d0a160bec25e81470b7e19cc234837b06f203e405183d50eb21d7c3bc80690d06191473f893b1902038c0928bf3083e1af448240e381c6242207cc5070a1a142c17d84bd028e16fc07c8f491f2a063c0718f4911221e4c48242fb897a03e4339837b06f21ee43e087790ebe05f41ea80a31e923e540c782ff05f6214217fc67f1176191c2f18c74831f243c460889d067e3fdc0c742fb86ca40ec15d418f86f6191c2068ec5084d054615d893b154a0544274885e82a32a9448484bd0ce60dec1bc885f11ee05f426e83eb0ef21d4c45d876702a1037606280dd031d0aee489846b1211063e489846b0cb5054608b8647084d051e1bd837907a61d7c3e080690d09037614f80c508d224242388151028e40ec06e8345031e0aec1c587e485771ac427384630cae1a643e58e45081a1f820c7d03d028e04947ca83b102e2026403d88e282a3139c25e867306f60de40c7815107d63e5405187d902fa1de4285875907aa1fa20c7c469057605460c786b109ce12f4339837b06f21de40a842bb824a0ec47ca82c7029601cc0b8418f82fa217a0a8c7b901c7103445d40dd81c640f4091811d01b9049e34c869b0cae179432740f98b8a131a077c0ef06010316062882d05fe0a0409389130ffa0aec19a86b102a212f41bc837b09ce19d40be87410f96402c2f287790f0a14443dc8aa11c5a063424e80b911ee03e4202888d1111038e0a3903b207a063c186830301c638b44d482c68577045c273867502a2065c250842282a312f41bc8e7505763ad405180b90166054215dce75097a0de415d80a3006602e40a8c0a902a2213441d85c50d0203e215dce750c9a39cc26c81170d62139c33a83770232214415d831b075e10143b582fb03961efc1c587df1799049e41686e9018a244c17f86750502139c08b882d024e0bac211c90910be05f423043f7826215421d7c37b06f2130c66e831b86f6130c21142ff905a0bfc18d89371276137c2a4431b818a244a125c4df04950bfe49d8281097a19cc353817d09d2176c3c387fd05fe14441718e751256102447b42ff8d6a24ac171c3590d7a3a0a125c4ff0a89031641687fd053e1334062824b1cde2c940aa80a9023a0b8c17f83af063621421d7cb251cde171c039811701460dec1bc84230eda1d7c1fb884d075e0f6c20484050b76216c42480e71f720e3c7db83bc87ef2c9473780a902aa1b3a17fcb25023a045c0aa806706f60ddc48188590846061c2628767124e232c3b784eb0cbe111a171c0670b32240c26088f28497019c12584b70916123c5b88e5709fa248a125c06706f60ddc17181170246047412588631246243406e84c508461ec44688767127e1dbc32f8cfa84970b8c08e8123022e0dec1bc867305fe108c3b3876d0ede1d7c12580a30172112442683f710751126054831b81ba08ac4b1424b824a047409180670892216445b824b09020574356831a889304740918377049204c442f824b81ba092a17fc0671206214406e84c50f622324226890f0cbe0bfa171ceb5016602a442f822b05c5031626680c508da24dc28b859906f639bc59281170b8e108c224876688db133428b8599018a0de448685f31cde2c9405185c708921d641ea83db081216ec33086c31f711126276817d06f60ddc1bc876f0ef211b42244599897212ec476446d86ee11b228bc0c509da05f4033837b06ee0de4491890311e639bc59284c10b8e045c21187670ede1de4224846d98ba) (q (ReplayFast.packedGroup 6 0x3b42d785b700aa041212ac57f01461ab42e98255173a04640a983410b2e1b8c3538b39162a29bc19385e920261b543e582130dfa0cf46258b86867b135c19e4255973a054c371857f01160be408c80a30d5a0d042cb8b510d4e2ddc59c8b1514de0c9c264827f0bd213bc80986d50f961f4437e87071896062c5c3811702ee05bc23c813117ba154412a869c8ba7054c1a085970ba608fc55d82f901160ad22bfd0371575090e36183730afe090a0c2c0bd03091ba63618a98879705bc1aec08b179108ee2fb801a82a7054c11d4285860a0f2a0cec28502423eea0a9cb751575053e1ae8153033a053c081423b84762e72371cae1174508ee11d833720562aea11dc23b15751b66046848502ed08ee17c83371c921ab460a840301162e8c5768b15047629ba36ac67514de2d440be900b06a23ff2213c5890f950d8610a827506c10e560458e5484670cac119410182021ec20a7c14f05c10db6083807505c108ee13a821506d9088e111823b0f410cfe1e3842709f2257432a8097072a0cfa369c4fb09b619dc368c3c70caa109c1ca82e11d290d0e27f80ed17690cfe1708f7c832b0d0c26f8ff1032908ae115807f067d1ac604687828677022c19d466582ae05c20c6c21b031911ce05580f7017e01cc0ba422b82760e34187813d028608ac07b83cc86db17a427786650b250d86390859301463cea19fc38d01d604f40a180f701f90ad610886b1041106361c382b506c203a409e814308e603dc7cc40db867e02e606d836d0172063410e811d003a1b3e07380fc8d9701cc00e46b781463e52358c57d0d623a62359c0e7187d1ac616485a28d4f1a9c5124129823e04a400e46a79cde2c942e3869b80e63bb218bc4df1cae3f9c7dc8d53062d087610e83cc8d270c3c18682f70df111ee1c5852108f51a46720836e8d1b03dc4d381068d0322a47f5467b9e621072337c5e909c1199606981048cc717441ff462f8c5e18c460e8520867b0d04349833d17d503267a28751019119861e1857b0775160e19485828a971b242a5464f92aa1acc4a745db8bb628b22fcca2b0d6228b2173c4ff05cd129e2538aca8be32d540ea898c894f3fac589447381d217e41c342c981ce193a0fac3870cde129c0748361030211cc7c485af1d1e0b240fa805f0be201c232dc2531499194e2828c308c9f01dc08245a792d61acc4b245998b32169a326c0df01ca007231bcb411fd62b4a319c5fb0c65163e10d858e8c6703b43c5400181720002315c0ed0bee2eba312c409091918060818105005a033a2fac5c30be710242f087251fdd178625d87810ec23fe22eec32f08ed176e3598a268b9b11c42c642438d860cdc34685cd048e090c5f482030c6503be27c838b111a1e2c29080ee8bab342c0e540ef8956034c62a80ee8b6b10244c945b39f4628522d6c5c51751169e5d386b51755166635986b11749163e19a8fb28b130d3c33a8aea8aff0c3c0bc457981ea28b22b9c9d71fd6262a2b7ca771fd628e22a4c32f065227622a2cf630d9114fe78486ec88ef1abc64540c588ee0312034c00900d1025e798809688db184c236437785ea0dda259c3391fb1063e08c818e882b19ec20a430989a612ca000cf8904360d541848333000114b65ac840b16f514ae03d897e835f19d40d74517816a15fc12241af842a0cac0bd827f035d093e57985bf15f1066e723830f0336093a0cac1d9006e00d40ca40979e12025a1dac3550436038c7c883b50b6d0f0628b80910b423a141e045178122168426c41f39d0a07cc7c8445d8af6117201fc9d50d662732015c03f005507ce74281f28a1f0ccc616450d8c223842283ca750d6629ea27ecac50d622b0a1bfc0bf06fd130617c84c089bb0a3c5d644d985f2083a0fac21b06663bfc2d7862503ea090a266c15702ed00060008240898f05343294499882629ca18ac4991e69035618a811501a9131629985ac89830bd45fc44ad841e08242ad86ec838f071c10644a1872615dc43b448f80b60144107448b8a5e1bd2226c4af08990ed61fa83b4890318042368e030c123832236c6050c223812230c5b30a7d07ae74290191f7e07ac4fc87bc889b12b461b832086ff11fc1bf43ad875a332a224c49b0ae5111e507847114390ee61dc8a7887db0fb422744278306271a1eac33f1c590ee60c88a60874b1c541204363937a274c323899a835b376c1d28dc88337127405040ef87e6119a05fc14b07a902be05780be812712e425d8b6e80f70d7c0d2895100f6024c3568fae81270cfc03d850501263ebc815864b01de192c8088f8906aa0db410d817f164a39bc29a811d02ba05ac80180af003a0e5423140ef81de1b220c8c6471491024e14089d300f60cfc0d689d500f6404419f819105d606b44de8fcd12ce024c3dc840d1335024e1a8864b067e40ac7c483550436390c71f82612016195c2f28eff01261bbc0698589033604c4231816b0a421d4a1afc2eb12cd07ee2028eac835b086c27d83630bea0ee41af86630cca1bbc0d6852b03f50f560a0801c80f701ec286850f0d5a0f542118b2506e605ac6ec442393a61ad44e6441994f21ad453a43d585021e4c0c9c9d50d62274a0a2ca7b0d6229e203dc33f053e0db42238995053e26f40c98fa913aa38d40c98281164a047473780af06da00740a2897108fe01ec0a3414585d6) (ReplayFast.packedGroup 6 0x72c04683610b763c3a1d9c0c512cd0dde1448543018a28ea170c4e9081216fc28887870eb60f5a062cf210189097e0d289ee83831c540e5419781421d74072815985c23f8400e40c5818a097c28281590e121d620acc2890a0a4044065843d024a3ad41f58e5705ea07040cb8671205205641bb816f0766122212fc331018a06940cb82f520221adc4a883731c72165c186840104be107e14480cb087a04b41e583410dee2bea200c289019606940f8425f834a28720f8ca2d0212282a062c0c503330bd42014109826e1b3a062c50505ea1ba4062825b061a069a062cb47034a287414490110ada1ba420f8b470802069423180c50f9a1f3c36d8729144e08541a681a509d209d42f485930332097c08481db0cae197c0f88a0a88c72d1c0d28a2c883f0a2480880ca880306945a389ee879b11bc507424f849e2b920cdc19b14450c46574846b15cd01c621d831100e105667ca83eb1e1a2f440ac433f82c60ada113c22711010cf651386b51455028611080df079202b405043118b0e118a12ac811020901de03b83e514a20ef2119c4d5078e1d320f5c67909fe10020eec6b90f11032e2a180cb03d609544e281dd046509564e28709046729a40d28a2283d7032c2a18a69034a07ac51185051532293c17a8bf683d729a40d28b471445032e19886370a860cfc17a80cb12fa073411986e9153234bc1b5830d06220c4c0f586ad0ea206941a68643145a091c4f781a509d212ec1968feb0b8a1ee42708e431c7e1794130865701de072c2238d0a848f0694515423392fa08cc0c981a512a208cc0928f9501460cc417a897d034a01ec12a8675069a05f44e98247130d09561a6817d12aa262c0928f95042a028c12a4233834a2d1c4a841cd92fa0bd419886370a8607343748a991a5e0dac1a281eb028a0bd43a889e314f628ec33a817b05ea12ec1988215014a0cac53c8feb04661f0a0e6c54312cd032e17a85051e4222b419e82f50662073406581a5067a3c8417a87510bb6289c0d289ef034a0d340ea8a2c867b032c0d2834d02fa0bd4198807b079a14ac5a381251f2a107c051833d13a2273c4c28675048d14ae327894f128e07544aa43cd92a20bd4201842300f60d340be8331024a3e54051833d139e26143398247842a091a19ec07b13a60de44c340cb85ea0cc428280cb06e6293c1b542338dbe159412340cb81960bd41988233039b165c1b981cd06d508ce51d82f50806141c53d834f03aa29d2065c2f500f60cf44b280cb080610644b489430c7a1f044ab87230465032e2d3896508123f344ab80cb12d50cf67ca80a3168e01ec53c8a3b06f22592123c2471fd509564eb85730ce6091e19685c5046907ae1d881b300fe01cc045833c839b0c341878693039a09540f58246867f18dc1e681a5067e14ac50a82f50ea226da295c1a5076214ac54c875d0366039c07086f88a570fac4a8433f834a3c8419f8a1505ea2d1c3a8852a867f0cfc35bc2f50a0a22b219fc33f07d63a2a295c9b51372252c29586b706f11d76082810300e60b823acc6c915311d5e5c5847116c91d461d881251f2a02a405982c7017e01cc0b743cd8a86259c52c82f507620cc41e687508c8711e409686428ea30bd42828f21067e22b2310c62105491b2e03f86ca879b2a641b5830f036601fc039801d05c20f323a3c47f0e8d0cfe1e383b109b60cfc3a6c0e705c20f8a3a3c641011a10a4082825184a205d21bcc21504ea0de415242358f721f0439f872304fa1d9411a433d83d60cf23a1cb6f08e22d623a0cb9108e22daa39ec09900391c96045836c8e4312f425f89e4871711fc1c5471f897e12e44ed46f980fe0072337c5c1065a19ba369c5371a09091605e82448b7b0cac2e180a50be50e2e1c585bc867f13e433b84db0da60cfa31bc56d15f9189635a86248b6b16d44c7456d8a8618dc51f81a513ea265473a81251d6a077438486f91612028c5668b19081215b238ac4bd054a102c7c347099c720c3417a837306621bdc5e346f98d5a2a62321c35d1ca1190623f8a948c6f150c58d8b47147e06944fa461f85c2041a2f6c6371655150e08c897513350e363648cb8850f197c58f422f8c820a1a04fc7b10a060d94321809f1c5e17b20c4c1891a4d075613a861e833711ac50e413b85ca1442075c65f134103160ea8a26807b00f400580c50a8501a6075850102760e34181813d02860b1c034819b045d187e27385e90b86187a37bc08b03651bd667c80eb0a020e3409e81430caa0b847a780ff1ad11bbe573847115b91b8e0168f108dab12fc25c8a1c8d9f197c129877302111ace4e08253133d1a9e05e85cf07c90b1632f82c4899b11e426645ef81be327a145c4cb0ce60c9405285ef1fd61ee43e1873f0dbe0a2a34ec059033a0b822f7c5c5014a2b7c7f545d388f2328a1c8c391083916de39187c10e95168609f8c0e8aff020c66643ad80b60ff21a0c009000a0562041c083075a376a041c3a70752333a03bc08300ee007219ec21d0039095605a85ee808f011c169415382a6090c12a414780e611fc0a342af829204fc07b41bb8b4206ec1de425582a60614623825502a638e43498aba83d70ec40f5807301ed07ae05583b1017e07ac35980f6839b0d0434481cd055e0ac411f811f043a007403986ce84ab054c1a0859704aa015610d83552056))) (q (q (ReplayFast.packedGroup 6 0x37ba0cac0c5032a06bc0d281f0835f278c5308a7b147e06bc52641959492069419f4079818a001c03581d1032a01e41258a6d03ba07a45ca824b174e2e2c084902916a907a61928b251cde171c03980a3022e137c19b84bb0b8610242fa85e10a221f443c3875b0ed20f6424a902903d22ae48158b1083d307a45a68253172107a619b84250f6e07a417c902b04160ad20f4cac502122a720eecb3d164a39bc2e380a30496170c20485e10fa22cd45a18b31021209842918b1f0cae18dc17781e880f329d45348b251cde171c051824b0b8610242f087d114f6094c03c41d183a207e403581a5066e07741b4c40304930be44f541dd83e228b4177835103aa3bbc4fa41d180d6001c0628a4914d2139425d8a7513c62984204807783a23a82035c00700ee39d403582e3205229645b9824916dd01ae03b8e7503ba2dcc06283691cea2dbc73a8b7f16f601ac08b8eb501460de4584831d15590da673a8b2a83bb01dc0038e7503ba40a41bb836916dd0dde73a8b7286d3092c73a8249970204245a541dd9cea296203bc007018a077403b836501fe091c0d284e9142a287420687b91c8638fc12482ef19260d4c2cb86bd060a28b446e83510d32034c32b85a10eb909260f886950af103fe062836080ef077400380c506ca06940ee80c5000e0d941b0824706d20bbc2748a15144e28745118715054a01ac50787b9022e02343b7816f026204fc02c82490e4a03fc1c180e100ed0da612381a50ce60c940be8a15144e07c450582a5069209fc3dc873f042a0d0c4fa43659492298453489e314f2046c03541dd800e07742e58a15034a29620eec33703ba0d9420182f91ab50d960d2859703e328740f88a2286c3069450141dd866e001c0628a59149229845348a7513c6136c0ee8a7b08060d1e17c8a3483bb10440ee87f104a628fc7c98a4c8537284c5048a1914220a6c4f8433f940e27f44ff810913ed0bae2088420856f001c4b3429d829a3952145c00714f109ce3878fea84cb101425d81fb09260f4a12dcb3103462c9a0f5ca610346295a0e9cb251cde051e0a385c6834712ec202847103461e1c288849309220a720d1c75b0ed209ca03cca3500f229320cec5c11705063e12986451e6d062607080e70466055c24284171d1904060ba816f090a04ba06cc4791b4103460cb809f827e0672043c0c515a500e600380c51491001e06280070232063c04f829f01ea125c0668189007225c406840398256021c01c80d90785034608c809f031e03d4003829f092e04ac08080d08313063c08c80f5000e125c095809f053e0404242897101a103660bb8203086e074c01c40d18bbe03344a883b7031233ca04fc18f06ca140c33c80070302031426a81010e3a2f0c0f5841501ea125c04f826502560344190836901b210dc0bb8a91005a0fa206cc18f0302140c003841502322f0c06883650cf2031438e84d503d6099404f832106d203641e3833f090a1cbc1fc84ad12f5063e08c8361031e0a7c003418f831e04644c3418f823227542a1811912a2063c0bd811904a61f2c2c48199834626520c7c9771341061e0628a02824711bc38a40f39612085457140b1842a05ec1454069942a3fac4f74007800e063c0c38aa5016203cc03489c509ca2e3c5b780f513021ed431289ba81e7001c0c780b1056e04f43d88aa5030e068c2a18069138a1394235819901e6048c07a8eb50146096c172858c84b711ac4dc8989076e273c19285f2833311ac272854301ea2c6c2da858c831f01a44de80690332063c1b0854312ee268412987cb1c8a10344e9418f831e001a0ccc9d500d301a4003c0070232066438e82eb1302068c2a1825b02f626c44cf8991042a0d1c080828b137d0bae0cc8aa50232001c0d1854304b6046c4e2846b0822012c0808997137226242de80f5139d066608c80c506ee26044a6817b13320bac4e281a303310dde08c897705d627141ab89d50a02068409886cf1341096e08c8950800f1bd44de86f504b6001c55289c5082211ac08085430236012c4e940078dea001c4de846b06c30bac4e240078dea001c4de4199932225dc4e0899f084e1aca003c00704b605ec37a85cb05d6271420881a30a86046c025898913ae265c4bb81991345001e12d817b0dea03140038981133227044dd82eb138a068c4bb89910536267a003c25b02f61bd400382eb138a10440d189770a86046c0258989139e275c4cb829b1345001e4bb82eb06ae0604062867709b60cdc0d18501092e0f1c72f84b5000e107411785411a35096e37a895083bb1f2c37e903518960f1405183e280d711ac03541998b1221aa062c0c5096e395c32480c5096e395c25f84bd04b606640ee8a2a833306646b2425b851240442a1836106620bd412d86b706e638e42cb830d083d096e17a852904b50d8606284b71cae1b52195ca770812296a06fc17501fa037c05f40c58512150c0628a3506560bd41d986f706e50cae0628a75018a0cac1d98a3b05ea0a2480880cb07ae13942b683790e2a028c21481ca86570a242a1832b018a2d1c53c432b8512150c062832b0dd229e2195c0c50656066453c432b818a0bd41d982892022032c1eb837706560d821ebc43d08d211bc2a38bbb1ca10d8628286c91c9228da195c2892022032c272856d018a278c53d8a75065616f42f4820114b2) (ReplayFast.packedGroup 6 0xbe402584690126014c2f18ab505f239d42ef846b00d6019456185c10c8e2a4c13a8db680d714142a58633157101960628a9680c3019c062804b08d2024c029808d066a001c777817500c229d45c5817d08d62cf45d28b19172a0c94339840d042a0d340a6806a80c3019c19a8b49009611a40498067066a3bbc73a80c500a62dc400385050d92392451a8a93158a19bc5614053811a0cd473a817f0cee2c940aa8e6f062e047405482c700c20bbc17c815d06ce014c19082230c9a0e3c1df80650afa03e2030cb25023a39bc163808d02ea01841dd40938096001c04980ef01e70be455a40ef8096001c0338e750eae024c19a8eef01de0d643a48ab481df1d0c20485c30e820c2c2918b0a814f11bc5ad409388e2072a035cf0516a9019e03581a500ce287203cc30703d1019e03580670096001c062847100f2072c0d284e91456289c15287b91c86092404686b10c8204c40a0814d025e282c01983491f4901e603581a5000e024c033806b009611c40e58a2700f20da45164079866e13a40be8249064a3bbc35889f5029a00bc13f8a0a80d7001c53080670096001c23881cb068e1d1a033c067009606940cd40678096001c2a3404b80ce03d403c806706b2001c0258e750e9228d42748abd0c4a2ab2025c07900ce01ac00381d105f2022c049804b09d2041c0d280a3144e0de431289f506862852025ca7513c6298408d804b0e8e12440e04093800e0314049407980f2019c1ac80a70e922b0a053c00700f23a72033c0ef0ce601ac05380671cea02cc093832501fe13a40be9029066a001c09983510baa2d2c5b7827f081a1ee439f80f3205618aa099cb811a162daa059c08d08fe38cc0838099016602fc0a3817081df049c07f84e902fa01e40338e7520520cd40bf806b16fe2eac5ab8b8f06a22b0c3a4902b06262c6c2c487cb0e0a1e1c130900b03f6195c2f280ef16d1049e07f807900ce39d403580c5168213a40628b43165617b41a8848d0f72101471f8127164d03fe03390291cea01e4035800714f229647f585c50f721f043e18e3f0ebe1e0453d8a61149a139c132834b024e295a033c07900d635940e882f903f2019c0a68353185a0c1419182d70cae077407f406783f2069403c81f901fe091c0e88d65193e034c19286510d061efc39a87b91c8619cc0be8a0b03a620ac516834904fe197432c85510e7e04d409982bf042e0864033829481ff03fc0fcc1d100f2001c0628a49000e278c53c8a6103d710343e186df085640da0eec247034a074e3288a2d00861a0a0e8c0071b45029e03c80070a0a029c73a854b0d92392451a84e915862af415286250f722ac45478e3f07bd029e062806b00f214143648e4903a20d8427485e303a638740d2847f014d074e0d28651048d074603c81af8a0a1b247248179800e28d2053c9e913da1c544f34079800e031419b80790b962f6c3618f6902f2165c1b98e49068a07440498d5b035e2962049c361149101e657080c5066e01e40538b25022e39bc051806b1cea074c0f584e902fa001c04981f906a208040ee8b8b03462d920eece7503f2024c0ee820b03462ad48158b0a84172aa48158b04840319d41928b25018a39d40bf83370cee001c5bd90290a5a07745a580530a222c2413f878506aa1c5a0fccb911702068c5b541eb9cea096c59540a780f207e403580790daa06940538a2c83d303b476b40a7800e029c4fa838b03b9029e19b902b13d501e6035800700f239d45928e6f022e028c0e981eb14b101e6035800700f213ec35c80a71cb229644f18a750b7a28fa03cc007066e01ac03c871f05de053477786b10329077627382010395065653d8a75147e09c452b4079818a001c5248325066e29ec4f18a75149a139c0bd827f005e28fc03bd02b146901ae00380c500d612ec03c8077032a13a40f482e32052082c15a848d080a072c71980d303ba2e14046810701463fac3e0875f0b8a09cc24a83da83bb3fac3dc8e4306de07745a642b597362e3c5d5810916ad082e274820b1fd612343dc84051c86072c71980d3166a0dbc58f420b96662cdc5a28109164107a6062807900d606540d28a03097628ac50e8a2303bb1044139419580ee01e40358007018a0d94171902914f23fac3dc8e3f032329ec32d8a6880ef01e403584bb00ee06540ee83590e9206445d28b8b04e6104455b419180f201dc0ee83590e92064403584e90c4a2b0a0eec191032a01dc03c806b097614142a581dd03d22e2c7f587b90ce605f4192827308222e645878351042a1cfc13f8b4f05762ada0f4c1dd0a0a01e403b8191066a2ea45cb8b8d02120e345aa41dd8a0a01e403b854b032213a419a806b0976170c20486250a221e1c72286c91c9232e40f48b0d03ba129a0f4c523158d077658181091639064603c806b000e33fc06284bb03ba15bc53b8a670f7e1dac52f819105d507763128a78832b01e40358007018a06542748b3d0c4a2d0203bc07900d6001c06281dd00ee13a40d2820b03d21894515420b9436189450f41e9897628a41398411144101de03b84e513ba29748078a6a80ef01dc4f0862513c901de25d83cf03d20cac03b8a6283d3403c3128a5e83bb065427481a5140a18945004195948a13945258625148d01e60358007066e01e45ed86c31ed205e42cb8373068a06540e8cb2502d6)) (q (ReplayFast.packedGroup 6 0x1a1432285bb0a2e02fc7d58f2901c60e4c3358157003a18fc817407989ce0d3c71f873f00f20f8412b8d82816729ec27385110f0a38fc03c80d90321012e237804b149101d6121800680d7001c06d800700d61e4c03a800700d6023408380b5015601a403b806d0456278c52081f1078227aa056c4850cc901d6003806b0f2601d2043c2f7025212ca03aca0f000e01ac3538a15145a101425d800700d608ac01784e713d6022c64f807501a6278c52082f91c92282c7f981b31456280c2e68a1d099a14ec51185110e060dba03cc34f0cea0932036c21b0bee03b48198c9f06b62eba035c007066602e4003806b06b23a244f5406b80d614143648e4913d501ae0038fa3144e01ac03680790976102427480071f462b844fa8a2d20261f4438387810a2211a44f582f9011605dc0ba81310216154403480d3088e0f3407e812b08e6288a03cc007030a16ca03bc41b06fd01b6003805594820ccc02a406b800e3e8c11589e280d310a416480f680cf08ac00340658d5e19ba000c0010b1d014e19a8eee80970a240654039822608ba017c0ab0439001e01c802f000e069451d4039805e012c14f89ee805f00bc0d2804b00a6012c01c8485053e001c0468e33020e01ac177818900c900e601781a50072012c029c29f12a100e601781a500ce19cc0298325007201b472486bd01160be4017817d00960a7c0628a2d06a201dc23483cd02ee05d4511812b029a02fc505827f0bde27d410a873f0f72021c03440778072012c14f806d00ce0be401784e9000e03142ea80871429019e01c806d1c921b0c03c405380960a7c0c34039805e0694025829f141e012c14f8a27015a014c1ac82f906d60c1c724808b00ce00bc274804b053e102c05982110b1601dc2e082a500721c5431087c108d209d436e8177144627d430e812b0242037c2f2808481670314025829f005e13a41ac82f906d60c1400380b31456020c38a40b386b2156c3d687a90dda076416a82e9001200140958bd880f3012c03bc29f1455019e03c80538a0a02b403b80ad01160be4017804b053e0314282833709ae069c6168eef068a019c02980ef034a289c05980b7145903be23c841302ee0aac21940b782fa0a6c0ea89f48167281c31b81d513f502b601781a500db012c14f89ea805f0adc0258007005e02342428e33020e0d1c035402f805e03d403640a785de174a043d037016e327c26a808b078e0db403a80ed18ee027c104859b042101b6003808714f229ec273817905f2022c0368a590baa11a4077406d81160be42738007018a292402584d5193e40dc056806d0412076c02d8157099a1a740b78a69149a04c413f82c480db01b47f44087805e001c3618e49146900be003802f12cd00e62728122805f001c53a803902f20be40258007011600bc04381b7042208242c580a70396121471581750256048402f801d01c23542053c40b0c4209d451f4087854a1f043918231147d00be01781791c921ae41454039800e29d40bc802f05f2012c14f80071c921ae43908039064a021c15287c30dbe1e0405384851c56045c09581210c9a3e64051818b13c5029e724835905f20dac0f2804b053e001c35c87210116072c20580a702ee04ac09081570c9a17ec82240a788d211e467f8510810f392435c8a7880f30b9c025402f805e06ba03bc6c91c91019e0458211041215f474c8011000a017c02d810101fa168c2a98a1680a70cdc2a981d900121c92017c053066e012c01c8325053e001c53a8a7b13c628fc273817b005e09fc5268c2d1469014e19b800700ed012e0258ae700f2019c02580530dde0c44059825e80a7014c0258067010e031412f902905c639d42748ad315ea2b8c57b8ad70b1a10140848add01662ba2043c05300961b0c7248a8880a7014c03cc04b130d014e0258af100f239d402985df010e012c06285e315ea2b8c32384090b7e383a029c04b15e203140258079014e11a402986ee814f029c03c8e6f01462c9408b8e75066a019c27484b90096031457184090346144456e878500a638fc0b581e71dde2b32053c0790496012c57b40878096021a03cc067034a012c4f7407180f23bba033c0071476012e02589bd00ce031402580071336029c192896702fa10343dc867300e2265410a834d0e7e09fc0494071866a01c2053c0a70096274a053c04b014e03065ba897a814f012c4e680c50096019c0038b251cde259c4cd811d014e03cc17c840305f20c94274817d13aa26541a881d5005e26dc13e827f018226840a483531f8903ce025897a814f012c19b8070812740a44d04071a05625ea033c04b000e3a42030c96913ae04244d1404b809611a404980f301260184033902905c60cd473a804b08d2001c0628b31014e1d0c3a085d70976298407c835102fa19d41928b8f169a3fac2e2827f0f721384721873f0bca084c10a8b0b06aa40ac76b826d01a603941fb807081f301840498b751569024e033804b08d211ac049808d1c6602cc08383af00d5024e0258471000e072a033c04b08d2024c03380f3811a38cc08380f300d5019e02584470126001c03340efa06e327c054c25102ed024e0258469000e11c40e5808d1c66041c03582f91b4501ae04682511529019e0d28a6080cb023471981070132033c01981710f360d02030c06105f22af403380c500c2) (ReplayFast.packedGroup 6 0x17042df8a8483bb2dec54385c5157d0756777835b060a0b540e9c1e3016d07462908f14839b001c03a41cb800e00620e0c5a50cc216aa0dec49b146106be21f84411a9d06b60d782a9035906e627784768367113c69c41af835a333c1cf8dcc80df127403741a9893a35b20d3c4f108fa146a0d2c6c5174906766dc8c711b6505161ae8176826736ec3098e14825704ac0038132815303ec054413b967a04ec0fb814482f30f1c2798d79012e0ffa0aec52f1485052e2678fe8828329d453c85bf14b1038e12780e30b860672071c5ad16f9036e1db829702ba04cc2e1817880f701ec4e24067805e0694033814b017e05040714067834a0ccc0c9836b061a00bc033902f0d9605ba033c0db005e06940c9806706e61ab40c8810501ce04a405b8093000e03e400c81eb00f1069652080b50666064c1b5835906e6290404286ad023202bc0a380b7007e327c13080d30d21068e29b8f22833711b4240860d0c32387a0cac57d0dce04120c9c2f9016d019e23c80668323022c05b4153811a01cc36583b11ad1001e0038152831b001c2d84049800e01220c4c00713bd061e0038b52830b001c2dc4183800e25ca0bfc007162d05e600389c882e7001c5bc4171800e2dda0aec007136505560038b88828f001c5c94145800e2cba09dc007167504d600381a88267001c4c1412b800e2bba093c0071739048e0038a708243121c0ba410b9da21b2204cc09901f63092084c4ef0bb903fe181895e81fb015c1cb40f9800e2892079c3ef089d03c675980ed0dfe3584719810500e635a2077c08d0b5503ae05e844a81c701fc07b8106810715fc0418de70756376206fce85075a3a62065c6c9009503261ac8749016d030617f8260817301d4269807b1f36271203dc07b16c601d203dc99b00f61ab47fd807480f701d403d8335053e40ac80280c120522b0c5628329153a02e455a40c19da20d5436290231fe902e632384c3015902de0038aba816b001c5a840b3800e2bb2057c00714dd01ee03a8b6300f6266a056c8a90d05024e0038b3880f701ec1c0807480f701d47af807a810b001c5ef407b80ea01ec042895912ca0a7c802896112d613ac1ef86af05fd02164ca807500f6401414f84ed010a38d44e689d5137a261c2618064810b0ca44e689d508ee26da03ec007162901ee03a89d30d8a06e203cc007170d01d600389ca80c319ec03e404b800e311a01fc007174500665d08007800e02b401f804b1d5d001e05a8019007e001c74b804b1379006603a803f000e0064285804b00f6271425e841100f201843e58769084219144cd82f5053238e203cc4110e3501d601f80071d2e012c00c807b138a139425e877f0a221e1471f8061807e001c025807b138a02cc049845913a9006601f801900c2021400c803f00e9018605780b900f202cc01f8007053e01ec4df89c520520182057c03f0502001a042c04b12a500660608019016900a607684f90da100660148079139e139c01f8007016e0a7c065807b085a26e44df8997138a10242358018805302e401f80071cde2c9408e80af016e0a7c5a3815502fe40a406f83550052086c7c48535010a24740b5863b0ad60b6c07885af087603244f940df80f200fc003807b138a1dfc76484e701be1f443c0813a81bf00fc12985f081b302f473840cb807e001c0598652818b04644e640c1807e012c060403d807a060c18f82330a99030605989d4817300fc0de8006816f00fc71a800681672b8405980ad815a1b9401f804b12f502ce05680b701ea02cc01f804b0172259c01f804b00f60a7c3da8e3516e2271427289b705ca26f42c6899b1f2a028c17040b9807e012c4e640b7807e012c74840b5807e012c4a840b3807e012c4e940ad807e001a03cc03f009501ae2be82d8807f02b403c806b007d02b603c806b0182064a043c0eb13a901e657080f500d6108a036d0411e4501ae043806d00d6176c08c8078810f01ac0368c9915c20cf40d2841880f306942834077860a18e2036c06d0b221ab4724806b1b4501b607a806b0bf204640d2814480d71ab403584df1ce61d4c1b985c702ce3bb2035c06b0b321ab4252406b8d5a0b8c1b982f909f901a608c81ca80cf05cc0ba807302ad012e03581a50096001c017822b00d20b2403380871469019e0258007005e01a400480770852028c11582c9148201ac25f806700da0d647448a3480db293413f832714d2023453d81910f961bf4625818b14c2045c36c80ad05be0b0a025c06b034a012c00383591d12046451a40678a862922025c0070096072c1998c151551012e035800700da063403c800700da063410d804b00d614141998a411f1240441aa8029184214f403381a5149a02cc234846f08e229a4530844d093205741da40b3869601ac00384e7097e14443c280ed1c7e3f2477f4079834a29ea036c04b00d6141408c806d0d9239240d28a3480db01ac0d2806b0096001c08c84bf032a11a4237847114d2298420984d7146a10d421982f91c9204ac090868908e62672033c4050a59012e02580670395012e003806d00ea01ac0d28007097e08ac3538079009629045248a5914f6073420284e7104a064203cc007045600bc03581a5097e05ec1938a4114b2101451f8a7914f6293433984e704fe173453080b308d211bc53484f9082607cc03c87b90d06)))) (q (q (q (ReplayFast.packedGroup 6 0x68c6f34017802e0024063421180ba0842075c61301d5098e1238cc484bf0a3469440e981d22cf212dc02d0d5104b671c8331061a3d0c156812d0da5095612a84d884b31b843d44257841e095603181ac84a313cc09c8d690de104e6279865502723b72126ca9d0cbe2b12125c5eb1e2906be2c08f8c82c302dc0b6851f035e069c04682f5016e05846b382ef0d5a1afc4e282df1cfa2a5c51a84b1153906be05b824b034f09340b68161016e04dc49481a709e20bd40b38ed105de0b7c73e8a9713d62a7456186af04fe09443e381af1e522ad20d7c057152e07b416785e3014e06bc55a425189e23eac3c68251156909361268abc84a3126c3e386ad1f3d06be08d8d24826f02dc0b68f01049a16ac17a80b702c20bbc0b68251026e09540d78ab884ab09344bd80730b5635a41cb81090916094e0cd8abc826f0dd46b382df146a2ae409b8b3d174e2d5428f86ad096104de16f8e7d152e2a7409b84b10cbe185c69f4251925215a2127c30f17ea03fa126c0b702da1a1a125c16102da1a8c759424984663782033c30f0606019a034c3a900d1091e1d1806884870e84034423b873e01a2119c39d00d108c61cd8068845f0eac0344219874e01a20d7c1af043108ae19c83a481b716ec06d42238c4e14fa0d2c6c70349088607d86e2843f0cbc33982630e9506be0d78d4d088a386210dc21b06660d5419042199a9237f42218dfe83cb02540f241f5820a01d20cdc19b090208640fa421d8b6e08c210cc4810c0e183c6da4217835a0fd431842118af6080607983968383070404141b9837201a20fdc0070d8a0dca041c083078601a20fcc3f301e634e20fbc40700d107ce0a784d100e907ae356804a810f021c4e241b99b82331c1cf8dbe835b0ef40d6806882134004003406980d226ba075c6191c45019e7da80fe80cb019c03a4001968206340f583b909e603ac0dc8b4303e61ab43638b3d02122cac267837b1f360d8c73a8a03065e019457e80011e8203b4045807309522eba032cb31098601942f48ad309c216ec52a410983d60ee40c68b41080e2c9c1b18309011a3d04501810915f907ce0c680eb03722d0c0f583b91682371428f8b2b08fa121c10f8b27080e07546ac8c9302ca15a458f8287026e351a0dcc9290d7e03d42438dc5167a2c9c2038b2a81d7266c5a081f303d60ee45a0818d15fa07dc59884c31e7a3ec45018b43065e07e459e85e903721abc59584e10b7603aa0fccfb1168629043438d5908fa15a410f82871bc507de57e818d168207e436381f683f32b4c0c68b411662130c59e806516861afc0fbce4903ed07ce7a0808b03ed07ae08c899a83d31b1c25141d5967a2e943238b8a8363073400c414185f20c62099cba71eaa2d52078c0811aa903766fc81330c0a180c6d440d184223f3c10440c186e60d541b8830705f2010a053c1f71585010e00d835501da095200dc35503aa006c356837306e20b3406e401b8036054400d8355203e06c400d80a70002010c193873709960304068814103e6046c530848301e1072e299837c81a308040688f97003503761838fde81a303040ea80010cae03740e581ea818300040ea801b0e6e195c060801b0e6e075432b80d10f7238fc06c8ba704c229d2068c0d10c96027c0f48af081a307e400d40438086006c0688a2701b30bbc6ac40d18036010c0008355203e28ac0ea86570e6e278c51682610f9639142068a1d065215c40688a14814f010c000801b06aa407c0ea8657014e03645158a2d04c21f2c722840d08ea287206cc0d900360d5480f81b184022b0a06cc0a70362075432b80d90f9609841778597029a0c1412c8ac481b3006c722874b110216ec23a8001081a07ac06c8ae6814f06c4021800100360d5480f87371a5e29e44f18549099605040f981170236029c530414186aa006c80f873714f217fc3a58881147616ec06c814083e71f0c36f818b01463b6a0d8c01b00021cdc0ea865708ea030617783731ab206945d38a7501822e2a074ca3315822acc0608abe81bb006c0ea80ed09e63d047808ed50ca9010e00d82bb01ba2af415d83550036407c73a80010e6e075432b8ac3146a2b1402181f28003006c1aa901f0e6e075432b8d2f01d206c45018a491cea0aec00090050bda072e0218ac4836303a41aa8d2f0d5a3a0c50140e985de006c1aa901f0e6e07546978f8906e6356435686bf14922b4c5a18b3d0cae09843e48b4080e3121c214808d0152041200dcc931a5e024c07480af03aa195c03881b10d4e006c0e581fb016506c60b881cb0d5a086452080ca81d3085c038820103aa0d540748bfd036108663dc8e3f0d5a006c10081d50cae0d542cb8307036200fc13080ae83630e1c29381b0842f01c40ea835517ee0b3411d40cb9fd602ca038c01b000e032a00dcc9303aa1a7c03882cd003501c60ea869f00e1082e05985c1024d0806176835506d60c1c2b041fb8d5a00fc13087cb1c8a10347f5807901a205c20fcc6c71af907d66d686031b5d053e268800681d303a40fc81f5029e088430041f986b603a44b182cb036107de55a8647152d07ce6148aac83e30ca41968ad283d730a42068b6e83ab0bbc0ea807083d33fac0cb8b7a83cf133c1e386ea83ab3bbc182835b05aa09a40ea82d7020a05340b180f083cb170c5bf41dd83ba079453e8aae83cb) (ReplayFast.packedGroup 6 0xf609880af00ea024c08d8079016200f40a340b184fe132c19780ad05221ce2052c41708f23a3204fc0070362023c265832f02f619cc0988075015e00fc05a8065030e02cc05285c51fd61a043e181470dbe09bc08b809f0126403c03c8479028202da04fc06501660cc480882f500fa085411a408f81f204c409a870b0e6202bc003829f039a023c2f1818d00ca00fc03a8e750bfe06c4339817d06a202d405981f1012605c413f80cb0f721cfc10a82791b3d023e14f806500ea39d419a81cd05ea38e40928751061a0ac45e7814508ca022c64f81bb0911001e69780070d5a324a003c0f5026201d400d807d030601940a780f90126001c0d88171016202ca003c00706a601d400d80f500ca0bbc34d836b060a064407081590012027c09f85a1008e072c1ca81d9011e12220c8cc9f02060164023400780ea0e2c003414f857602da0a6c217020904c605b833b00e904be1e88cee80b7016c01bc209041e00dc5b34121841202da03bc12f05de01dc0a68121203a024441c8f52825f01dc23f814d0262199c26382ef05b204bc43741318d92324a097c091053904360fb89cc818f35c410c8d7480ef001c23a800708fa1a1c7809025018e143c2ef814d00d601dc69785e306c60edc13e40c79a5e001c23e8077029a0bbc0ba8ca301722a2a03bc00708fa13e40a681cf1f360e540a78d2f0bc601dc0b080c7014e04c46f040c78106162c05380c680ef13e4003847d029a006c69783950d3616540e78175194601fc097810d06a6011a003c19100ea0bbc0cc8479029a001c69785970bc6063403b845504d106660a682ef02e901ae2d582f1004a01aa0c8c19100e901ae0bf806b0b4501a60348231199105fe2d580250f5104c60348cd481b3034c07a89d481a701d434a80d3139a1b1c06c8d5905ea147c23e848302d6021c33683630bc634ac4cd811b1379036606989cd01b201d2069c32f136e13242df86af0ae21ee471f80d309c204c44db84c9065e1abc2df84e106bd04c635789c50fe204c2069c0d30bd204c60cc896681a717a42f289b7065e1abc2b887b91c7e390c34a82610cae034c04389950b5225ea069c2610cae01d423e817f026215440698d6082ff407403a41738e6600942d5413b9b2a08646cc412d81220402091ce5b004a1bb206dc0db0bbe37e2071c26718b611ea040c28d1bb9013e07d804f1be2377467582191bd2022c0b48d230de63a6a027c3f50c5a066c093402b9be2373c1198ddc804b00ac1b980250d7e01d4015859d004a0d6402785571cd63774003812c804b155c0278ddd01c6155c2ce8559009e05cc0a5855b005600ec19a8333010205fc39580810b3a155c2ad802b0b3e013c0b98559029600ec0718331004a35c409d8edb0446048c30281be810316742ab855b0056167c02781730ab2052c01d80e30662009419983351ae204ec06680811e82088c0df81db8c0a3652071c5570ab600ac2ce804f02e615642e48f510296038c6b8813b0a6214bc3d7836b004a0d5428481bf0bd2079456641bf9c260a3c6e1417f9ae233d4671828f0f5e00920b9c1cd0d9100963478024827700ac0278dc10b3a15642ad804f005635c43d78be5167904b61058018808333641238dd68057048c0fe8207009e156c2ab8d7104da04b40158ddd037e1c347268ebd1996361c6e480411e7e0ae4145843d0dc2378c16081651a8500ae096816b0ab6013c6b882070ab21c646658de11a4200ac6a1412d8ab6013c103826d1ae2048c0fe85570b3e04ac6ee8ccb1b0e06fc38687111c9a3c9c82a8ddf07ea357c687412b9bb2332c1238dc88247013c6ca411983aa09a2027c1190b3a167c0918b7b139a156c2ab85590256013c0458173027608ec6b7812d1b7d05ce17b8b3d02aa32fc6648293046232dc0b58ccc82ab01a411d8d6f1b960a4c0b58d1e827732fc663812d851e1ebc59e404f9bee367c1348dd307a207fc6768d8b01f615d40278d771a2504ae08c859d139a022c08c859d0b3e2734093855b0aae15640958069020a13cc07085d1039e11f40968dec825727340938cbf19aa3344662822d09e604aa096c1271f3611f4268828903a904ae0938af102120a52091c59d0232048c09341198d42156c2ab85590b3a046433f812b025a11241f28ca9048a028c09d80f90996082c44087c30dbe09bc08b8c3902aa0bdc1594155831a37da09dc557029604b62cf81f7025a04642e08ae30aae156c09d412d8b3e07dc095855b0aae04b4571813b838a3a22096c1f71b3609d418e8b088257167c0fb89b700ea048e2ab814a8233167c0fb85570ab2046403a803b029626e208cc59f03ee0464091800702e5048e2cf81f70232156401d8b7e810313cc2ce85310a5e020410381ff0442033c1b9809b013a1afc1ff85fd0a1209aa08cc59f0d42156c2ab859d02960f940518245195203e4003812b1fd2135409687270232001c091808b05f204147a0820901a605fc0ed8275069a0972096c1550dfa3914625813b05ee04b214cc28d0c26180c6ce42958186073c0ea428d9b9e08ec668428b871215d46c3408f811e2f5a144cfe305ee3f54094426984d23782143c35b00c60fc478542819bd637441238cd284fb383c71082191c3509ce6688de9048e373a138c0691bd109b64808cca84d3374c11d8cd484cb093455c40c79bda)) (q (ReplayFast.packedGroup 6 0x122a06fc0df024b032c2ef410d8c0e18646ce40f39bbe18246ca40df807a02c42dd86ad0016037c00180f3024a0412079c0e70401037e092803d01ea037c0658f8b0192023c4e280630cd201d412682ef05b1037e0658f8b0666023c01e80b10b761ab4005850f0006049406f8063072e0834107801104720d9c17940df8b76000c07983ed021a3bfc06f81c6824b010c07e403d81c6032c245808f0106025c01e8057072e073424541178606093a086c5d90e8a1182063c6290142023a054c629016d025e04b81d880d304ac03480a9199902fe69d85d1020902ae7288536815304ac11d8dca81230be40d34043815203d408b80b303e6067401e80d70086001c4db89d301222732054c0f5022e010c4bd40a58566029a04dc4dd04bd025e04d8219012d026e6ed82311b990246048803d03ee16fc6ee409783b2090c6e4407780ee023c25584a080ef045c047817f08b900f607a80b7028e07cc056803d014a025a01ec0f5010603d40d28117007a056c22f81b10b0a059c0a380ad03e605140ca85df1f1201dc2628d730cd500f601e80f5016e04940a380ad01c6008a01ec03d0136028c71c83311f3900f607a809b014606140a380ad022e010c05b81f3014a05140ca85df1f120224054803d107e049a054c09b014603d40a381f3015a051409285e3022e010c04889b706c604346f040a58c52122c1c28091011d028e17c8160813703d405b8147015a07cc04180978c52155c245879b0b4502360788043814606240458161011a01fc0398145031e0dcc06481a5008602842ef83971cd6015401780bf012e1b2c68c812701f6019a021c19d011605841b980c9028a028c03f8043133a39ac02a80a9015607141ff8f0902a6075a021c189011a06a4059808b02c20dcc096818f028a028c03f80a50152033c04d808b011a12dc0b0837301921ab4021808b03ba37a2021c40f0276094c2f280431e12358c06381dd158a28d45448ac304521382052c103009e0fd40cd8b7b15e217140cc40a3814a022c04680a303b337646e582331bcd0296045808d014a08c412180a31bb5001e1cc800683a707a40034017802e001a0e8c24b000d073e1288006827304e400341cd89c6001a0a5c14b000d035e06b8006837f0bec00341bd9dba001a0ddc1e7000d01c60388006836f074400341b1a03a001a0d4c595000d01be0378006834b06f4003419d8352001a0bcc179000d06660d28006832b24a400341938cfa001a0a8c151000d06463438006831f146c003418d8ace001a0c5cd79000d06267e98006830f1b040034185893e001a0c1c3fb000d05f61ba800682f73714003417184ee001a0acced1000d00ee01d800682af114c003414f96c6001a0a3cf9b000d05166ac800682830a5c00341359986001a098c54f000d04b66bf8006824f3584003412588ea001a090c3dd000d047e74f8006823739ec003411789e2001a080c513000d03e6241800681eb11f400340f189e6001a077c487000d03b635d800681d713d400340e589ee001a071c6c7000d032e362800681931afc00340b78a3e001a05ac51d000d02ce28c80068163145400340af89a6001a056c4cf000d0296045808d1b9208646e680a3800e147c72d87d281430424245409f833a03ac2868e0a81273c04003407980fa015c03c407d800e3a7c03c80fb00f900a6003801509e6133c0768029063501f66b4845280f3001c2678e9501f635e203acdf519ae08bc6f140659756197c5ab404b800e0f1c2798e9f02963d943d2815d1a1100fe04380da802b001c00586ad002900f60718006803f3c540034019821a26da003c019000e073400f8e39024a0d640858a98803f0734003801900ea39d403285df030a0a7c0f585e3031a389406486c8803303e4098818900ca007c00381eb024e01d40e68019016600f4177801b00fa08740db9031016d00f601e82f5007e02da01ec131015e02d41a4800703d601940598127039a00643a587b9065e19cc049827f043e1cfc03e8213000e073403a804b0d9203b42fd8ed6803f001c00f803d0afa023c0e98078811f16ac01285a280f3023c00f803d0afa34bc81482ef00f207bc3aa8011000a040203cc01f00ea0bbc69781cd00f2354421480a9090a06342f18d9e80f301f4032807880bf365c1318d92803f00f400f80070afa027c01285a300ea02840e686c906b238e40fe874900be3d0474c405f8022001402f812c814301d401e801f1c92065204fc03d003e2fbc0fa403d807a023e0038075011603ba042c3531c7a165a01ec193007901e6003812704ea02ca01ec03d024100fe00381cd0a8a0dca01ec55b000e01d40e6803d06e61b241ac836b066234f407881d8807b001c0e68a531cd5001e0f580f5013e001c0d8808f09960cbc0bd867300ea04c40e680af007e02d40b88065030e02cc01e8079012609fc05687cb04c2402c04285e50146062c37d87010e7e1f1410982151ca601f40c680a1032e3b5c07281570149028e03a80a3206e02da056c4cb02f619cc37e8e450b06089c1374079800e023c04f8171016a00fc0d884cb065e01d419882f51c720c3403c83b1023e051c0c782b080f31a6c3ae80e102b100f6003808f00ca027c0b880b5007e06c4265832f00ea045c01e833105ea38e418683cb028a0ac40b186450d3602b430f83b1028d) (ReplayFast.packedGroup 6 0x35a40a58e9502ae173c11040258566009417e828301ed01460bd81230319013e1e380f10cc60632024c09b17a5011e6a18cbb04763502022c18d0316004c21782d2807b2fc475382f5015500ae01589d480670064704401382c606b422b801300c6116c0b28084802703e40b181ad1e36114422b806308b6004c03a897b01e206bc082801507e6099405886a48057254406989d2804b0ac4159833905f90006000814501de03d401580bf008e00042d582590042023c04580250a7215f4083807d007a034401982bd16aa0a640fd82a68067330411d8d84805f01446b4806d010100ae000814500ba058c0b4800101f203d40778045006603ec1f28049005e00ac3098b7b07a233a41198ce4809303bc07a80f90002011c02e816902c6011401980fb07ca022c03980631daa35a4027819b16f60f44670812f15360af466f403381de03d407c8001008e01740b48163008a01cc03c80331ad207440848008806700bc015861300922b847908032809319b40998d151bea01246ea4045811601ac0818c9700de014405e837303f63cac052804480df008c050806f01fa06f2035c0fb00d6008c1b9406b823612ac1e486cb022a0c14186836a80bb011c00080ef01ea041c082825700d606b402c805d1ad22b841cb85850d9a002405e815d029501ae12b814d01da01663368088808f00040a2800101de011c2d5806b004a022c0a4813f01a2041c08280350e79011e000859706a6006c182805900e6058c045804680b303d40778107020a06b4031805d041e0e5c2c282d900b20abc08480a103ba0012036c0230c59000607c80ef013a05b4082810702d603d417c82f505de027c0718217017e13040368269007600040aa8cbf052632da04fc0f901de041407a85ab035a01741fa8397024202842c28055026601d204ec2f902da03d40df856905de03bc04e80e302f502762d5808984ca01d203cc0ef01ea01e2040cd3b1ad218c203fc623036d01f6663823b1b7d015603e8055033604141fa81ac80ab03bc03e85ff0042023c2bd805480fb17fc077807d011201fc636802b0336020402b8d6901763842044c07d18da03bc04e802b0336015c6b480bb013e185404440bb8d5a02c400583ec813b17fc077807e811336b430d809e8103369430b8e0280fb03bc040807d0c26183c6cc407d81de05042f180811b2a184403e808b014d02062ff807f811616aa03ecdb10c26381a002c0050101017e05780ad001d00166688ddd04e203d46688ddd00be37c42e88d110a4a001400882710e32351410280bf1ead017e668822f1bb9014602b807c809b1cec67b40419bc600f666b823b1ba900ce2f181d50089007600e8191011a01a42bd808e803b0234041400d80be00340118032801b0074006403384e6181414040218aee023a00ec60b050100360208dee801300241fe810500ae04041ff8103013a00b400e874f0046003406780f502d2022c0b18397022a346406a852f060a02ea006c00907fa041476a81690099002608080e1001a008400483f90956008c019808b0b560774015403381f202c40118107035a01540bf85ab007a1b4c02681c9019d002600680b10d5a002c00483f30006307c17c81dc8013008400680e101ce02c401186ad001612bc0f682110066002402680cf020e013c04581dc809b0404058810b1aba38b2019c0b10d5a002c25780e707de03e40d94021801a05a407080e7020e00cc00e811d019d003607080e70162008c356800b0042013400e8051001a043c1f981ad011e015407c81290a6e046202ac2991bbe020414c81da801b008c073804d001a038400e802300a2008408080b10d5a002c07a816f00aa0714033819b035a018c1f981ed022601d435582dd0265019e74485aa80ab015410185aa80ab041c11e823701621ab400581ad07e6044c1b3832080a303ec07f816d1cd50136004868c801b039c01080e10162008c356800b001a007408883f302c606b404785ab0afa02040e1803d053236543028dde807b1e9c134843903a9008e0718023007a032c245808f036a058c0d6402381c6008a022c1271ba608cc6f9402f9b2a36641198d928047037c01e81011c52008c06381ad024a089408485d90abe00bc02680fb008a01441198ce51ade04346c98ee91a6101466b88d9501e609ec39687131a62339a026c0df004604941fe804582120142017c0df007a008c09281091f1600bc063804d07fa399c0224051819201540444045835a022c07a81690d963dc40228df501920992026c0df007a04047148023024a04242ec855d0abe031c0d680fb011601fc0b6822b00ce39aa011c125007a008c080819f0032343c7ab8d428047006406f803d020201342d581ad00a2409c150825b01f205b401182b3022e029c093ce07049237ea08bc68b0482045c0d08eb0809b006406f803d020238a4026855f047e17647378ae1024e06b43d48123011e15f41018de305b20fe47bd8086824f05a4093404d86660894026803d016205a41ea8099020204ac01e80b102d20f5404c8eb1048104ae7548240809b00f400c8d710356037c0808e29035a155c3d48123011e15f42ec8de307f2377c2b1804d1b0e2b8434484ab04d2119c31a812b0aaa1c3436b83011c9a077c0f085e7057204ca095c26d173e35c2093cce71f06348206fc0df0196))) (q (q (ReplayFast.packedGroup 5 0x25ec000c00d01de009c003800105ea0be41778091013e16ac0df8058800300340778003004e001c1b981fb0192000404582550446013c0044001802a0dcc064800d000203bc01380070b56004c00b8f530cda09942d58dc71a96363c2188e08802f05bc001869710720a8a00ac1fb06e6000c00680ef004e001c0b4815f020a00542d5801710de10bc0c68008802f0dcc0648f5300b100560068169020a057c0778001004e001c12a85d1011e06e402385630afa01346c34011801a009c00380af00f6053c0ac8135066a0f9c08e8e7502d205ac1638597013e016c0824003801a000c0ac816b00a5000e1aa800d01f2001c00180cb1f5e406c0bd81308007008400680ef002a004400d835501f2009c0038e39029616ec00181bb0072086c00b83908043165c00680ef004e008401282ef00360d541828287008900961778021001a412481581e302c60a12010c355001a03bc003808f0b5600842be8e612055004600d800d01de065c00880288037003407780f9004e001c01280010036030480880c90046178c33680550266075470b402582a200aa00ec72b0bbe03341db8cf2801b0034046802701460dcc06480cb00f6024c015400f82660254032400d810600940168027016e00bc17c8093001e00740038021001a2732017c007004a3d2a016c007077605fa012c027000e065401285690cda072c0bb817505a207045208d2f006d00960168025016e009c007402582fa00b40e6819d016e15ec013800705ea0be4177880b007a10ec06b802f07ea323471985af004900be0c1817d016e1ab40e68027000e099406e80c501ba03a2016c57b000e023a013c027000e01b407a8076804f010c07a8082803b01c400e40258196038c0be803e801f03bc038807b0126032c0be802a800f074c003800f020e01bc81b81370289003e071801f00de01ec4a881f3015a03644e9400780d203e4037802d005e0004003816d02d201cc045818701f6068c0128031004e012454b4007801e01a407c803501c6001c54c80a6806b003c322803a801f01a4007818704d203e403a85e2805f01bc03d800f005a01440668063005e00d40e28192805f3be409c400f805a01bc05f852500f6003c0358f64805b00b401780e3029900be03c806900de038c00380f1016a18bc02f8d68805b01e4037802d00ae00bc05c81cf013202b402e407980d206b40b6814480d301e404b8069015a02a418a80b280d301a4016806f003a01ec0078099039d01a6034807980de007403d8093003a003c2928083013200b40e7407585ea0512037c0f5032101b607780430f3501ae2e7814a80c7008c03f405d80ae) (ReplayFast.packedGroup 3 0xc00680ef004e001c02580190039005e287897a802b009c0068001010e19b400b858b01de25ec00d8255002a058c6a58f571a2d006e00480010006006c08f848f1b4d006e009800900020044001800d01de001c4b780db1c92008c4ce4017804e00343368001010e000c07780f9000e005c630801b195e32b401980f103760f1c030811e8037003407780270ba2014400d4017804e00343368001010e03bc0038017011e15ec0c5801b801a004c07c80ef000e023c29b85ab000200642458df9076e030c1b18e16802f009c3368001010e382400ac001000600340778007003205e40a5401383e6032c00f400985f2)) (q (ReplayFast.packedGroup 2 0x4f40138977002a02c4356800b002e008c0028171002627140d6804100ce003a00bc0e503020f1c25a845103663cc40c6400980120dca00ac35701ca05cc39781ac8023004c0048001001a03bc07c8007002203ac0648f211692178c1b18333016a02b400c85df076e383a008c001002a005c00980010022) (ReplayFast.packedGroup 1 0xd01de03e4008818112b6103c0a1813d00121ab4058800b03f20034008895b02c600040778009000e03e400183570286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25926 : (runProg 6 (evenMask 217) (s25926,get4 s25926 0) p25926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z5123,Z1029,Z1029⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6254 u34 34) u98 98),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,Z7794,Z2841,Z2841⟩⟩,⟨⟨Z179,Z4314,Z179,Z179⟩,⟨(R u93 Z1281 93),(R Z5315 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2279,(R (R Z6565 u34 34) u98 98),Z2279,Z2279⟩,Z3179⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4652,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1483 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7085 u34 34) u98 98),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4806 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5815 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z7553,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5179,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2157 u34 34),Z6386,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2866,Z7834,Z2866,Z2866⟩⟩,⟨⟨Z244,Z4376,Z244,Z244⟩,⟨Z1344,(R Z5375 u20 20),Z1344,Z1344⟩,⟨(R u109 Z2317 109),(R Z6616 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3245⟩,⟨⟨(R u76 Z489 76),(R (R Z4700 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z5596,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7249 u34 34) u98 98) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3528⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1826,(R (R Z5866 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2673,(R (R Z7660 u88 88) u104 104),Z2673,Z2673⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4200,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),Z5233,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,(R Z6460 u88 88),Z2198,Z2198⟩,(R u113 Z2939 113)⟩,⟨⟨Z291,Z4467,Z291,Z291⟩,⟨Z1380,(R Z5414 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2334 45),(R (R Z6808 u34 34) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3304⟩,⟨⟨(R u76 Z542 76),Z4732,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R (R Z7353 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R Z907 u20 20),(R Z4888 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1869 u104 104),Z6024,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2749,(R (R (R Z7689 u34 34) u98 98) u104 104),Z2749,Z2749⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4244 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,(R (R Z5295 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2238,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2238,Z2238⟩,(R Z3023 u60 60)⟩,⟨⟨(R u103 Z330 103),(R (R Z4578 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z5477,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨Z2381,(R (R Z6982 u34 34) u98 98),Z2381,Z2381⟩,Z3351⟩,⟨⟨(R u76 Z599 76),(R Z4777 u8 8),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1593 93),Z5779,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R Z7506 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩,⟨⟨(R Z960 u20 20),Z5069,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z6131 u34 34) u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2785,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2785,Z2785⟩,(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),Z5129,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2044,Z6276,Z2044,Z2044⟩,⟨Z2847,(R Z7806 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z183,Z4331,Z183,Z183⟩,⟨Z1307,(R (R (R Z5324 u20 20) u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2289 u124 124),(R Z6572 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3195⟩,⟨⟨(R u1 Z408 1),(R (R Z4663 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u16 Z2444 16),Z7091,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3472⟩,⟨⟨(R u16 Z682 16),(R Z4811 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1791 u39 39),Z5845,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4176,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,Z5188,Z1106,Z1106⟩,⟨Z2165,(R Z6402 u88 88),Z2165,Z2165⟩,Z2877⟩,⟨⟨Z275,Z4405,Z275,Z275⟩,⟨Z1349,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1349,Z1349⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3261⟩,⟨⟨(R u76 Z499 76),Z4708,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),Z5621,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z7269 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3540⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32),(R Z4862 u8 8),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32)⟩,⟨Z1836,Z5871,Z1836,Z1836⟩,⟨(R Z2678 u124 124),(R (R Z7665 u88 88) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4215,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2211,(R Z6468 u88 88),Z2211,Z2211⟩,Z2989⟩,⟨⟨Z295,Z4487,Z295,Z295⟩,⟨Z1389,Z5421,Z1389,Z1389⟩,⟨(R u45 Z2338 45),(R (R Z6839 u34 34) u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u76 Z546 76),(R Z4758 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5671,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z7364,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z923,(R Z4894 u8 8),Z923,Z923⟩,⟨(R u109 Z1906 109),(R (R Z6062 u34 34) u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2773,Z2773⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4252,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1193,(R (R Z5300 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2242,(R (R Z6546 u34 34) u98 98),Z2242,Z2242⟩,(R Z3046 u124 124)⟩,⟨⟨Z334,Z4587,Z334,Z334⟩,⟨(R u96 Z1440 96),(R (R Z5496 u60 60) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2386 45),(R (R Z6995 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3357⟩,⟨⟨(R u76 Z606 76),(R Z4782 u8 8),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u96 Z1645 96),(R (R Z5786 u60 60) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2578 49),Z7516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3708⟩,⟨⟨Z979,(R Z5084 u20 20),Z979,Z979⟩,⟨(R Z1975 u98 98),Z6146,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2796,(R (R Z7749 u34 34) u98 98),Z2796,Z2796⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),Z5159,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R Z7811 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z187 76),Z4343,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1323,(R Z5336 u20 20),Z1323,Z1323⟩,⟨(R u45 Z2302 45),Z6584,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3208⟩,⟨⟨(R u65 Z447 65),Z4679,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2456,(R (R Z7132 u34 34) u98 98),Z2456,Z2456⟩,Z3495⟩,⟨⟨(R Z720 u80 80),(R Z4819 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1800,(R (R Z5851 u60 60) u124 124),Z1800,Z1800⟩,⟨(R Z2651 u20 20),Z7630,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4183,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,(R Z5198 u20 20),Z1117,Z1117⟩,⟨Z2178,Z6414,Z2178,Z2178⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z282,Z4432,Z282,Z282⟩,⟨Z1356,(R Z5389 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3267⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5635 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2507 113),Z7309,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1852,Z5968,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z7675 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4227,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z5268,Z1155,Z1155⟩,⟨Z2219,(R Z6480 u88 88),Z2219,Z2219⟩,(R Z2995 u124 124)⟩,⟨⟨Z299,Z4507,Z299,Z299⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨(R u109 Z2358 109),(R (R Z6843 u34 34) u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3320⟩,⟨⟨Z551,(R (R (R Z4765 u8 8) u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1569 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),Z7490,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3647⟩,⟨⟨Z930,(R Z4900 u8 8),Z930,Z930⟩,⟨Z1940,(R Z6070 u104 104),Z1940,Z1940⟩,⟨Z2777,(R (R Z7737 u34 34) u98 98),Z2777,Z2777⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4276 u20 20),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1198 u88 88),Z5305,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2253,(R (R Z6554 u34 34) u98 98),Z2253,Z2253⟩,(R Z3050 u124 124)⟩,⟨⟨(R u103 Z342 103),Z4599,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u76 Z1447 76),(R (R Z5503 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2409 109),(R Z7009 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3384⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4786 u8 8) u20 20),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5800,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u49 Z2589 49),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3718⟩,⟨⟨Z986,Z5106,Z986,Z986⟩,⟨(R u103 Z2019 103),Z6162,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,(R (R Z7754 u34 34) u98 98),Z2820,Z2820⟩,(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),Z5164,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7821,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4360 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1332,(R Z5353 u20 20),Z1332,Z1332⟩,⟨(R u109 Z2313 109),(R Z6606 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3234⟩,⟨⟨Z465,Z4691,Z465,Z465⟩,⟨(R u93 Z1495 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7205 u34 34) u98 98),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3503⟩,⟨⟨(R u16 Z729 16),(R Z4831 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1818,Z5859,Z1818,Z1818⟩,⟨Z2660,(R (R (R Z7646 u34 34) u88 88) u98 98),Z2660,Z2660⟩,Z3797⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4190 u20 20),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R Z2187 u98 98),Z6434,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u113 Z2927 113)⟩,⟨⟨Z287,Z4456,Z287,Z287⟩,⟨Z1360,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z6766,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z533 u12 12),(R (R Z4724 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z7314,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z900,(R Z4874 u8 8),Z900,Z900⟩,⟨(R (R Z1865 u98 98) u104 104),Z5996,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2731,(R Z7681 u88 88),Z2731,Z2731⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4235,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R Z5282 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2229,Z6518,Z2229,Z2229⟩,Z3012⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4564,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1410,Z5464,Z1410,Z1410⟩,⟨(R u109 Z2362 109),(R (R Z6847 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3331⟩,⟨⟨Z564,(R Z4770 u8 8),Z564,Z564⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5758 u60 60) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2550 113),Z7495,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩,⟨⟨Z934,Z5060,Z934,Z934⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨Z2781,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2781,Z2781⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4300 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R Z5310 u60 60) u124 124),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u76 Z2272 76),(R (R Z6560 u34 34) u98 98),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z347,(R (R Z4612 u60 60) u124 124),Z347,Z347⟩,⟨(R u96 (R u76 Z1456 76) 96),Z5508,(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7054,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩,⟨⟨Z618,(R (R Z4795 u8 8) u20 20),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5809,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z7533,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨Z1019,Z5117,Z1019,Z1019⟩,⟨(R (R u103 Z2024 103) u104 104),Z6218,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7761 u34 34) u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4036 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4047 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z5124 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u103 Z2029 103),(R (R Z6256 u34 34) u98 98),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R Z7803 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z180,Z4320,Z180,Z180⟩,⟨(R u93 Z1286 93),(R Z5317 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u76 Z2281 76),(R (R Z6566 u34 34) u98 98),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3181⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4655,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),Z5530,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),Z7086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4808 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4167,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,(R (R Z5180 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z2158 u34 34),Z6388,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2867,Z7836,Z2867,Z2867⟩⟩,⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1345,(R Z5376 u20 20),Z1345,Z1345⟩,⟨(R u109 Z2318 109),(R Z6622 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3246⟩,⟨⟨(R u76 Z496 76),Z4703,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,Z5612,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R (R Z7252 u34 34) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩,⟨⟨(R Z774 u80 80),(R Z4847 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1827,(R (R Z5867 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2675 u124 124),(R (R Z7661 u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4203,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),Z5237,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R (R Z6462 u88 88) u104 104),Z2199,Z2199⟩,Z2942⟩,⟨⟨Z292,Z4475,Z292,Z292⟩,⟨Z1383,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2335 45),Z6809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u76 Z543 76),(R Z4751 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1536 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3594⟩,⟨⟨Z920,(R Z4890 u8 8),Z920,Z920⟩,⟨(R (R Z1870 u98 98) u104 104),Z6030,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2750,(R Z7708 u104 104),Z2750,Z2750⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4247,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5296,Z1187,Z1187⟩,⟨Z2239,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2239,Z2239⟩,Z3037⟩,⟨⟨Z331,(R (R Z4579 u60 60) u124 124),Z331,Z331⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5478 u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2382,(R Z6984 u104 104),Z2382,Z2382⟩,Z3352⟩,⟨⟨(R u76 Z600 76),(R Z4778 u8 8),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1594 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R (R Z7512 u34 34) u98 98),Z2575,Z2575⟩,Z3689⟩,⟨⟨Z967,(R (R Z5070 u60 60) u124 124),Z967,Z967⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6132 u34 34) u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2786,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2786,Z2786⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2047,Z6278,Z2047,Z2047⟩,⟨Z2849,(R Z7807 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u76 Z184 76),Z4332,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1315,(R Z5325 u20 20),Z1315,Z1315⟩,⟨(R u45 Z2297 45),Z6574,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3199⟩,⟨⟨(R u65 Z434 65),(R (R Z4664 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2453 16),Z7092,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3473⟩,⟨⟨Z696,(R Z4812 u8 8),Z696,Z696⟩,⟨(R u103 Z1796 103),(R (R Z5847 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R (R Z7594 u34 34) u98 98),Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4177 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R Z5190 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2166,(R Z6404 u88 88),Z2166,Z2166⟩,(R Z2887 u104 104)⟩,⟨⟨Z276,Z4407,Z276,Z276⟩,⟨Z1353,(R Z5380 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩,⟨⟨(R u76 Z500 76),(R (R Z4711 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1508 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z7290,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4863 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R Z5872 u60 60) u124 124),Z1837,Z1837⟩,⟨(R Z2679 u124 124),(R (R Z7666 u88 88) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4216,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5245,Z1148,Z1148⟩,⟨Z2212,(R Z6470 u88 88),Z2212,Z2212⟩,Z2991⟩,⟨⟨Z296,Z4495,Z296,Z296⟩,⟨Z1394,Z5425,Z1394,Z1394⟩,⟨(R u45 Z2339 45),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3317⟩,⟨⟨(R u76 Z547 76),(R Z4759 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z7375 u104 104),Z2522,Z2522⟩,Z3620⟩,⟨⟨Z924,(R (R (R Z4895 u8 8) u60 60) u124 124),Z924,Z924⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6064 u34 34) u98 98),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2774,(R (R Z7734 u34 34) u98 98),Z2774,Z2774⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4254 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),Z5301,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2243,(R (R Z6548 u34 34) u98 98),Z2243,Z2243⟩,(R Z3047 u124 124)⟩,⟨⟨(R u103 Z335 103),Z4588,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u76 Z1442 76),Z5499,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2394 45),(R (R Z6996 u34 34) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3359⟩,⟨⟨(R u76 Z607 76),(R Z4783 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R Z5787 u60 60) u124 124),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2579 49),Z7518,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨Z983,(R (R (R Z5085 u20 20) u60 60) u124 124),Z983,Z983⟩,⟨(R (R Z1976 u98 98) u104 104),Z6154,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7750 u34 34) u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,Z5161,Z1042,Z1042⟩,⟨(R u109 Z2110 109),(R Z6356 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,(R Z7812 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z190,Z4344,Z190,Z190⟩,⟨Z1327,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z6586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3209⟩,⟨⟨(R u65 Z452 65),(R (R Z4683 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),Z5575,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,(R (R Z7134 u34 34) u98 98),Z2467,Z2467⟩,Z3496⟩,⟨⟨(R Z721 u80 80),(R Z4822 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z5854 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7643 u34 34) u88 88) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z5204 u20 20),Z1119,Z1119⟩,⟨(R Z2183 u98 98),Z6416,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z284,Z4436,Z284,Z284⟩,⟨Z1357,(R Z5399 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3272⟩,⟨⟨Z524,Z4719,Z524,Z524⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5636,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2508 113),(R (R Z7310 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5984 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z7677 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4228,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z5272,Z1158,Z1158⟩,⟨Z2220,(R Z6488 u88 88),Z2220,Z2220⟩,(R Z2996 u124 124)⟩,⟨⟨Z300,Z4511,Z300,Z300⟩,⟨Z1407,(R (R Z5440 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2359 109),(R (R Z6844 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3324⟩,⟨⟨Z555,(R Z4766 u8 8),Z555,Z555⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5701,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2529 49),(R (R Z7491 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649⟩,⟨⟨Z931,(R (R (R Z4901 u8 8) u60 60) u124 124),Z931,Z931⟩,⟨(R Z1945 u34 34),Z6078,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2778,(R (R Z7738 u34 34) u98 98),Z2778,Z2778⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4280 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1199 u88 88),Z5306,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6556 u34 34) u98 98),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u103 Z344 103),Z4603,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u96 Z1450 96),Z5505,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3385⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4789 u8 8) u20 20),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z5804 u60 60) u124 124),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u49 Z2590 49),(R (R Z7524 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨Z988,Z5111,Z988,Z988⟩,⟨(R u103 Z2021 103),(R (R Z6193 u34 34) u98 98),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2821 103),(R (R Z7756 u34 34) u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5174,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2860,Z7824,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z4364,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R Z5359 u20 20),Z1335,Z1335⟩,⟨(R u109 Z2314 109),(R Z6608 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3235⟩,⟨⟨Z478,Z4694,Z478,Z478⟩,⟨(R u93 Z1496 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),Z7208,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3505⟩,⟨⟨Z750,(R (R (R Z4835 u8 8) u60 60) u124 124),Z750,Z750⟩,⟨Z1823,(R (R Z5860 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2661,(R (R (R Z7647 u34 34) u88 88) u98 98),Z2661,Z2661⟩,Z3799⟩⟩,⟨⟨⟨Z88,Z4195,Z88,Z88⟩,⟨Z1131,(R (R Z5219 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z2188 u98 98),(R (R (R Z6454 u34 34) u88 88) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u113 Z2928 113)⟩,⟨⟨Z288,(R (R Z4459 u60 60) u124 124),Z288,Z288⟩,⟨Z1368,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2331 45),(R (R Z6769 u34 34) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3298⟩,⟨⟨(R Z536 u12 12),(R (R Z4727 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1532 93),Z5645,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z7318,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨Z901,(R Z4885 u8 8),Z901,Z901⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5998 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2734,(R Z7683 u88 88),Z2734,Z2734⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4239,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨Z2235,(R (R Z6534 u34 34) u98 98),Z2235,Z2235⟩,Z3015⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4567,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1411,Z5469,Z1411,Z1411⟩,⟨(R u109 Z2363 109),(R (R Z6949 u34 34) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3333⟩,⟨⟨(R u76 Z593 76),(R Z4772 u8 8),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z7499,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨Z936,Z5066,Z936,Z936⟩,⟨(R Z1949 u34 34),Z6114,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2782,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2782,Z2782⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z5311 u60 60) u124 124),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2273,(R (R Z6561 u34 34) u98 98),Z2273,Z2273⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z380,Z4615,Z380,Z380⟩,⟨(R u29 Z1471 29),Z5517,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),Z7082,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5811 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z7546,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩,⟨⟨Z1023,Z5118,Z1023,Z1023⟩,⟨(R (R u103 Z2025 103) u104 104),Z6240,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7773 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z5125,Z1031,Z1031⟩,⟨Z2041,(R Z6262 u104 104),Z2041,Z2041⟩,⟨Z2844,(R Z7804 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z181 76),Z4323,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1292 93),(R Z5318 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u76 Z2283 76),(R (R Z6568 u34 34) u98 98),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3182⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4659,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1485 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z7088,Z2435,Z2435⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4809 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),(R (R Z5840 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4168,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z5184 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2159,Z6394,Z2159,Z2159⟩,⟨Z2868,Z7847,Z2868,Z2868⟩⟩,⟨⟨Z267,Z4386,Z267,Z267⟩,⟨Z1347,(R Z5377 u20 20),Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R Z6626 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3258⟩,⟨⟨(R u76 Z497 76),Z4704,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1505 29),Z5613,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z7254 u34 34) u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3533⟩,⟨⟨(R u16 Z781 16),(R Z4859 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1828,(R (R Z5869 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2676 u124 124),(R (R Z7662 u88 88) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4204,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),Z5241,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,(R (R Z6464 u88 88) u104 104),Z2209,Z2209⟩,Z2946⟩,⟨⟨Z293,Z4476,Z293,Z293⟩,⟨Z1386,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1386,Z1386⟩,⟨(R u45 Z2336 45),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u76 Z544 76),(R (R Z4752 u8 8) u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1553,Z5652,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R Z7357 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩,⟨⟨Z921,(R (R (R Z4891 u8 8) u60 60) u124 124),Z921,Z921⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2754,(R Z7709 u104 104),Z2754,Z2754⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4248,Z139,Z139⟩,⟨Z1190,Z5297,Z1190,Z1190⟩,⟨Z2240,(R (R Z6542 u34 34) u98 98),Z2240,Z2240⟩,Z3042⟩,⟨⟨Z332,(R (R Z4580 u60 60) u124 124),Z332,Z332⟩,⟨(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),Z5480,(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2383 45),(R (R Z6992 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3353⟩,⟨⟨(R u76 Z601 76),(R Z4780 u8 8),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1595 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),Z7513,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3691⟩,⟨⟨Z968,Z5071,Z968,Z968⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6138 u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2787,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2787,Z2787⟩,(R Z4011 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z5153,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6280,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2850,(R Z7808 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z185 76),Z4334,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1321,(R Z5328 u20 20),Z1321,Z1321⟩,⟨(R u45 Z2299 45),Z6578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3206⟩,⟨⟨(R u65 Z440 65),Z4667,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2454 16),Z7093,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3488⟩,⟨⟨(R Z718 u80 80),(R Z4814 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z1797 103),Z5848,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),(R Z7597 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4179 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5191 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2174,(R (R Z6410 u34 34) u98 98),Z2174,Z2174⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z277,(R (R Z4410 u60 60) u124 124),Z277,Z277⟩,⟨Z1354,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3264⟩,⟨⟨(R u76 Z501 76),(R (R Z4712 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),Z5623,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z7307,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4864 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,(R Z5907 u88 88),Z1838,Z1838⟩,⟨(R Z2680 u124 124),(R Z7673 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4219,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1152,(R (R Z5255 u60 60) u124 124),Z1152,Z1152⟩,⟨Z2215,(R Z6472 u88 88),Z2215,Z2215⟩,(R Z2993 u124 124)⟩,⟨⟨Z297,(R (R Z4503 u60 60) u124 124),Z297,Z297⟩,⟨Z1395,(R (R Z5428 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2356 109),(R (R Z6841 u34 34) u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩,⟨⟨(R u76 Z548 76),(R Z4761 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7377,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩,⟨⟨Z926,(R (R (R Z4898 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6065,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R (R Z7735 u34 34) u98 98),Z2775,Z2775⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4256 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),Z5302,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2244,(R (R Z6550 u34 34) u98 98),Z2244,Z2244⟩,(R Z3048 u124 124)⟩,⟨⟨(R u103 Z336 103),Z4595,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u96 Z1444 96),(R (R Z5500 u60 60) u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2395 45),(R (R Z6998 u34 34) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3373⟩,⟨⟨(R u76 Z611 76),(R (R Z4784 u8 8) u20 20),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5788,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2587 49),Z7520,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3712⟩,⟨⟨Z984,(R Z5086 u20 20),Z984,Z984⟩,⟨(R u103 Z2015 103),Z6156,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R (R Z7751 u34 34) u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2857,(R Z7813 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z194,Z4356,Z194,Z194⟩,⟨Z1329,(R Z5342 u20 20),Z1329,Z1329⟩,⟨(R u45 Z2306 45),Z6588,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨Z455,(R (R Z4684 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1493 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,(R (R Z7135 u34 34) u98 98),Z2473,Z2473⟩,Z3498⟩,⟨⟨Z722,(R (R (R Z4823 u8 8) u60 60) u124 124),Z722,Z722⟩,⟨(R u103 Z1809 103),(R (R Z5857 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1120,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z2184 u98 98),(R Z6418 u104 104),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u49 Z2895 49)⟩,⟨⟨Z285,Z4447,Z285,Z285⟩,⟨Z1358,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6696,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3278⟩,⟨⟨Z529,Z4720,Z529,Z529⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5640 u60 60) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2509 113),Z7311,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1854,(R (R Z5990 u34 34) u98 98),Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z7678 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4231,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,Z5273,Z1160,Z1160⟩,⟨Z2223,(R (R Z6494 u34 34) u98 98),Z2223,Z2223⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z321 u8 8),Z4555,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨(R u109 Z2360 109),(R (R Z6845 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3325⟩,⟨⟨Z556,(R Z4767 u8 8),Z556,Z556⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5702 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2531 49),Z7492,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩,⟨⟨Z932,(R (R (R Z4902 u8 8) u60 60) u124 124),Z932,Z932⟩,⟨(R Z1946 u34 34),Z6082,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2779,(R (R Z7739 u34 34) u98 98),Z2779,Z2779⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨Z173,(R Z4291 u20 20),Z173,Z173⟩,⟨Z1205,(R (R Z5307 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2269,(R (R Z6557 u34 34) u98 98),Z2269,Z2269⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u103 Z345 103),Z4608,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z5506 u60 60) u124 124),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u109 Z2411 109),(R Z7013 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3386⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4790 u8 8) u20 20),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5807,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u49 Z2591 49),(R (R Z7525 u34 34) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨Z1017,(R (R Z5112 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u103 Z2022 103),(R (R Z6194 u34 34) u98 98),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,(R (R Z7757 u34 34) u98 98),Z2822,Z2822⟩,(R Z4034 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4152,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,Z6378,Z2133,Z2133⟩,⟨Z2861,Z7831,Z2861,Z2861⟩⟩,⟨⟨(R u65 Z227 65),Z4367,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1336,Z1336⟩,⟨(R u109 Z2315 109),(R Z6612 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u76 Z486 76),Z4696,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1497 93),Z5586,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7240 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3506⟩,⟨⟨(R Z771 u80 80),(R Z4839 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1824,(R (R Z5863 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2667,(R (R (R Z7648 u34 34) u88 88) u98 98),Z2667,Z2667⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5220,Z1138,Z1138⟩,⟨Z2189,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2189,Z2189⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,(R (R Z4460 u60 60) u124 124),Z289,Z289⟩,⟨Z1369,(R (R (R Z5412 u20 20) u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z6770,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u76 Z539 76),(R (R Z4728 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1533 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),Z7323,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4886 u8 8) u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6000 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2742,(R Z7685 u88 88),Z2742,Z2742⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4240,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,Z5292,Z1169,Z1169⟩,⟨Z2236,(R (R Z6535 u34 34) u98 98),Z2236,Z2236⟩,Z3017⟩,⟨⟨Z328,Z4568,Z328,Z328⟩,⟨Z1412,(R (R Z5470 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2364 109),Z6952,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3335⟩,⟨⟨(R u76 Z594 76),(R Z4774 u8 8),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1591 93),Z5774,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R Z7501 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3674⟩,⟨⟨(R Z957 u20 20),Z5067,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1950 u34 34),Z6118,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2783,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2783,Z2783⟩,(R (R Z3988 u8 8) u20 20)⟩⟩,⟨⟨⟨Z177,(R (R (R Z4304 u20 20) u60 60) u124 124),Z177,Z177⟩,⟨Z1254,Z5312,Z1254,Z1254⟩,⟨(R u76 Z2275 76),(R (R Z6562 u34 34) u98 98),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4616,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1472 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),(R Z7083 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4799 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5813,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z7548,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩,⟨⟨Z1024,Z5120,Z1024,Z1024⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6246 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,Z7776,Z2835,Z2835⟩,(R (R (R Z4039 u8 8) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4123,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z5126,Z1035,Z1035⟩,⟨Z2042,Z6270,Z2042,Z2042⟩,⟨Z2846,(R Z7805 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z182 76),Z4330,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1304,(R Z5323 u20 20),Z1304,Z1304⟩,⟨(R u76 Z2286 76),(R Z6570 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3183⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4660,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z5550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2442 16),Z7089,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3465⟩,⟨⟨Z671,(R (R (R Z4810 u8 8) u60 60) u124 124),Z671,Z671⟩,⟨Z1789,(R (R Z5844 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4175,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5187 u60 60) u124 124),Z1105,Z1105⟩,⟨(R Z2161 u34 34),Z6396,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2871,Z7849,Z2871,Z2871⟩⟩,⟨⟨(R Z269 u8 8),Z4402,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1348,(R Z5378 u20 20),Z1348,Z1348⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3260⟩,⟨⟨(R u76 Z498 76),Z4707,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1506 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),(R Z7267 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3538⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4861 u8 8),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1835,(R (R Z5870 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2677,(R (R Z7663 u88 88) u104 104),Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4207,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),Z5243,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2210,(R Z6466 u88 88),Z2210,Z2210⟩,Z2965⟩,⟨⟨Z294,Z4479,Z294,Z294⟩,⟨Z1388,(R Z5417 u20 20),Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R (R Z6829 u34 34) u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u76 Z545 76),(R Z4753 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R (R Z7360 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩,⟨⟨Z922,(R Z4893 u8 8),Z922,Z922⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6050,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,(R Z7710 u104 104),Z2764,Z2764⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4251,Z141,Z141⟩,⟨Z1192,Z5299,Z1192,Z1192⟩,⟨Z2241,(R (R Z6544 u34 34) u98 98),Z2241,Z2241⟩,Z3044⟩,⟨⟨(R u103 Z333 103),Z4584,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),(R (R Z5491 u60 60) u124 124),(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2385 45),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3355⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 Z1639 96),Z5785,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2577 49),Z7515,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3707⟩,⟨⟨Z970,(R Z5078 u20 20),Z970,Z970⟩,⟨(R Z1974 u104 104),(R Z6140 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2791,(R (R Z7748 u34 34) u98 98),Z2791,Z2791⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6350,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R Z7809 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z186,Z4336,Z186,Z186⟩,⟨Z1322,(R Z5331 u20 20),Z1322,Z1322⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3207⟩,⟨⟨(R u65 Z441 65),Z4671,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5573,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2455 16),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3489⟩,⟨⟨(R Z719 u80 80),(R Z4817 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z5850 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7610 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4180 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R Z5193 u20 20),Z1111,Z1111⟩,⟨Z2175,(R (R Z6412 u34 34) u98 98),Z2175,Z2175⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z281,(R (R Z4411 u60 60) u124 124),Z281,Z281⟩,⟨Z1355,(R Z5388 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3266⟩,⟨⟨Z510,Z4715,Z510,Z510⟩,⟨(R u29 Z1510 29),Z5633,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),(R Z7308 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1840 u34 34),Z5954,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u49 Z2682 49),(R Z7674 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4220,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5256,Z1154,Z1154⟩,⟨Z2217,(R Z6476 u88 88),Z2217,Z2217⟩,(R Z2994 u124 124)⟩,⟨⟨Z298,(R (R Z4504 u60 60) u124 124),Z298,Z298⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨(R u109 Z2357 109),(R (R Z6842 u34 34) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3319⟩,⟨⟨Z550,(R Z4764 u8 8),Z550,Z550⟩,⟨(R u29 Z1568 29),Z5694,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z7386,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩,⟨⟨Z927,(R Z4899 u8 8),Z927,Z927⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2776,(R (R Z7736 u34 34) u98 98),Z2776,Z2776⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4258 u20 20),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2247,(R (R Z6552 u34 34) u98 98),Z2247,Z2247⟩,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z341 103),Z4596,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5501,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2398 45),(R (R Z6999 u34 34) u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3382⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4785 u8 8) u20 20),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5799 u60 60) u124 124),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2588 49),(R (R Z7522 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩,⟨⟨Z985,(R (R Z5099 u60 60) u124 124),Z985,Z985⟩,⟨(R u103 Z2016 103),Z6158,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),(R (R Z7753 u34 34) u98 98),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R Z4027 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),Z5163,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2116 109),(R (R Z6364 u34 34) u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2858,(R Z7815 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4359 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2312 45),(R Z6602 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3216⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨(R u93 Z1494 93),Z5579,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),(R Z7150 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3501⟩,⟨⟨Z724,(R Z4824 u8 8),Z724,Z724⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z7645 u34 34) u88 88) u98 98),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4188,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5206 u20 20),Z1127,Z1127⟩,⟨(R Z2186 u98 98),Z6426,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u113 Z2921 113)⟩,⟨⟨Z286,Z4451,Z286,Z286⟩,⟨Z1359,(R Z5404 u20 20),Z1359,Z1359⟩,⟨Z2329,(R (R Z6754 u34 34) u98 98),Z2329,Z2329⟩,Z3293⟩,⟨⟨Z531,(R (R Z4723 u60 60) u124 124),Z531,Z531⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5641,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2510 113),Z7313,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3569⟩,⟨⟨Z883,(R (R (R Z4873 u8 8) u60 60) u124 124),Z883,Z883⟩,⟨Z1864,(R (R Z5992 u34 34) u98 98),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z7679 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4232,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z5274 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2224,(R (R Z6496 u34 34) u98 98),Z2224,Z2224⟩,Z2999⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4556,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1409,(R (R Z5451 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2361 109),(R (R Z6846 u34 34) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨Z557,(R Z4769 u8 8),Z557,Z557⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5705 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2549 113),Z7494,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩,⟨⟨Z933,(R Z4903 u8 8),Z933,Z933⟩,⟨(R Z1947 u34 34),Z6086,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2780,(R (R Z7740 u34 34) u98 98),Z2780,Z2780⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4294 u20 20),Z174,Z174⟩,⟨(R (R Z1224 u8 8) u20 20),Z5308,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2270,(R (R Z6558 u34 34) u98 98),Z2270,Z2270⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 Z346 103),(R (R Z4611 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u76 Z1453 76),(R (R Z5507 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2412 109),Z7039,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4792 u8 8) u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5808 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z7532,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩,⟨⟨Z1018,Z5115,Z1018,Z1018⟩,⟨(R u103 Z2023 103),(R (R Z6196 u34 34) u98 98),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2823 103),(R (R Z7760 u34 34) u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4035 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,⟨(R u93 Z1077 93),Z5176,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,Z6382,Z2152,Z2152⟩,⟨Z2864,Z7833,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z232 65),Z4374,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R Z5373 u20 20),Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R Z6614 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3242⟩,⟨⟨(R u76 Z488 76),(R (R Z4699 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7248 u34 34) u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3527⟩,⟨⟨(R Z772 u80 80),(R Z4842 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1825,Z5864,Z1825,Z1825⟩,⟨Z2670,(R (R (R Z7649 u34 34) u88 88) u98 98),Z2670,Z2670⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4198,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5232 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2197,(R Z6458 u88 88),Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨Z290,Z4463,Z290,Z290⟩,⟨Z1370,(R Z5413 u20 20),Z1370,Z1370⟩,⟨(R u45 Z2333 45),(R (R Z6796 u34 34) u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u76 Z541 76),Z4731,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1534 93),Z5648,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R Z7341 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R Z906 u20 20),(R Z4887 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1868 u98 98),Z6016,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2748,(R (R Z7688 u34 34) u98 98),Z2748,Z2748⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4243 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,Z5294,Z1170,Z1170⟩,⟨Z2237,(R (R Z6536 u34 34) u98 98),Z2237,Z2237⟩,Z3018⟩,⟨⟨Z329,Z4576,Z329,Z329⟩,⟨Z1413,Z5476,Z1413,Z1413⟩,⟨(R u109 Z2365 109),(R (R Z6961 u34 34) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3337⟩,⟨⟨(R u76 Z595 76),(R Z4775 u8 8),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1592 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R Z7505 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨(R Z959 u20 20),Z5068,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1970,(R (R Z6130 u34 34) u98 98),Z1970,Z1970⟩,⟨Z2784,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2784,Z2784⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4308 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u29 Z1255 29),(R Z5313 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u76 Z2277 76),(R (R Z6564 u34 34) u98 98),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3158⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4619,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1475 29),Z5528,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7084,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4804 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5814 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z7550,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3738⟩,⟨⟨Z1025,Z5121,Z1025,Z1025⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6248 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,Z7785,Z2840,Z2840⟩,(R (R (R Z4040 u8 8) u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25926 ok25926)
