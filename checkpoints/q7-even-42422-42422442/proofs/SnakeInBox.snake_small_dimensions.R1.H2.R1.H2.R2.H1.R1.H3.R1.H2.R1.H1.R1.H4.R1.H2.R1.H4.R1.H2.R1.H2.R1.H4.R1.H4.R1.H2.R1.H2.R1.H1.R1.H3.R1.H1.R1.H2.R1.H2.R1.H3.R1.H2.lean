import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s26657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212852920336) (lf 96762929283120) (lf 57349)) (node (lf 819750800901554310) (lf 9371810764144247308312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1468229558381068294) (lf 7896161332227578953792) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1080994218401956012) (lf 138005084799064) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1006739467) (lf 918841537910636588) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1130531058946473992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662517) (lf 78074720927756) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 963886874261880899) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 9371729710346070769708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 1130533258775068692) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 8707610878401625505806) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1080962874132037648) (lf 48929945329673) (lf 48929945329673)) (node (lf 499765) (lf 8265096203806836424750) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 1062940781927301158) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 107763951239216) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 123158389325840) (lf 1062963868517204048) (lf 1597579)) (node (lf 3288637449) (lf 6420178592157042720796) (lf 3288637449) (lf 3288637449)) (node (lf 127556637982856) (lf 8855392030659290234956) (lf 127556637982856) (lf 127556637982856)) (node (lf 1144046262788374702) (lf 5534662808028219293704) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 81000834017446539126980612) (lf 864790088998453300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 6715398556030482104350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1130494775330652172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 129751768203276) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235077) (lf 711652306021711888) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 8265006130714777223212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 11006148635) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 135249863294996) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 14227767312) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 8855301945472603127860) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 1130533260654116912) (lf 7047274535) (lf 7047274535)) (node (lf 3408215) (lf 135253084520516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 783715955829489692) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 7527055294175667142684) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 8265105231896812109908) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 114358336749576) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 12886237248) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446929) (lf 8264961087021922041886) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108003719927611542) (lf 1098963530625744908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 1062926485121597452) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 1080949679992307728) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 9371900847131911159852) (lf 4362543157) (lf 4362543157)) (node (lf 12986944728738600517712) (lf 1269848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506477) (lf 114359276273686) (lf 3506477) (lf 3506477))) (node (node (lf 10551816850382935736334) (lf 7895909108658213191704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 138004682096696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195235) (lf 135255903092846) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 7527136358968959959068) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 747672307484549128) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 7231871349203642138632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44533509398541) (lf 1008918479804039244) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 131951999451166) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 1130512367651176462) (lf 1827037) (lf 1827037)) (node (lf 8523620417) (lf 91268994875406) (lf 8523620417) (lf 8523620417))) (node (node (lf 118209782210711) (lf 954857684640038928) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 105564793733166) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 891802896575283236) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 7584194637) (lf 1130538759554515012) (lf 7584194637) (lf 7584194637)) (node (lf 3252619) (lf 1107975676205924388) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214463729680) (lf 9076843016143592292400) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8855355973274968883224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382981) (lf 8265105220901695832128) (lf 14027382981) (lf 14027382981)) (node (lf 62129856929839) (lf 1130534363923857512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8265105201110486532124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 1130534357481406472) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 8707529812508821061644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465157) (lf 1080980471888609364) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319459988) (lf 8264952087519248678956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761941) (lf 792718756635082774) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 8560081961807954444302) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988180) (lf 12214255632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 8855401021365870575662) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 1130537658029604902) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 129754184122416) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 864774695835664408) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 8264852999531353325596) (lf 7046733833) (lf 7046733833)) (node (lf 15772262603) (lf 8855446073854818779212) (lf 15772262603) (lf 15772262603)) (node (lf 7584211053) (lf 6493893499862860808200) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049477) (lf 1008905279020490804) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 8264925058224903012382) (lf 4362477615) (lf 4362477615)) (node (lf 48934106488855) (lf 882790748511567884) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 6493992581253686394892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 819738698689216528) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 7822338316140471222316) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 11812429872) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 7305658332095684329492) (lf 3522845) (lf 3522845))) (node (node (lf 10478020865789331144716) (lf 17046683664) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1130538758212337712) (lf 7986798631) (lf 7986798631)) (node (lf 3293529) (lf 135253218738246) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074183301) (lf 878307490923020316) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8855220867485170778140) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9371954913417183887446) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107241) (lf 130851011411976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95667109314694) (lf 963875879145463872) (lf 95667109314694) (lf 95667109314694)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 698139315632504846) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800687) (lf 1062926485121859596) (lf 8523800687) (lf 8523800687))) (node (node (lf 118207768879251) (lf 810734797835190288) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 123709958095056) (lf 15838961772) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 130851950936086) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572064459407374) (lf 8264852997332330070040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304816) (lf 8265006136212335362102) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175145191) (lf 891820488761327684) (lf 16175145191) (lf 16175145191)) (node (lf 3228009) (lf 747687704002871332) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355835527) (lf 954870333990141982) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756624) (lf 1130500272620437512) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986913395) (lf 9002758780282980319240) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750792) (lf 14227767363) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 9371900839435329765406) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 114358739402766) (lf 7584096321) (lf 7584096321))) (node (node (lf 7896026205551489900690) (lf 819750793317302288) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1062939682415673380) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 129753378816036) (lf 3473729) (lf 3473729))) (node (node (lf 125906229436549) (lf 9371756720948718764056) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940561512599404548) (lf 8855446061760190873654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315497005) (lf 1130533262130511942) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 8560081975002093977638) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 1335312) (lf 108857557303352) (lf 1335429)) (node (lf 7046750245) (lf 131951596797976) (lf 7046750245) (lf 7046750245)) (node (lf 14027382921) (lf 9371954901322555981888) (lf 14027382921) (lf 14027382921)) (node (lf 132507192090799) (lf 1130537662861443182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 24740152582155) (lf 1144008871808360492) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318524477583) (lf 6420241643651337650206) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726246480931749908) (lf 1130538755527983112) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 90169349013516) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190675) (lf 1144031961552699459) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7527091331768779194412) (lf 65424767508519) (lf 65424767508519)) (node (lf 761885) (lf 1130511268676403222) (lf 761885) (lf 761885)) (node (lf 3457297) (lf 1071934784022183950) (lf 3457297) (lf 3457297))) (node (node (lf 84122707067016) (lf 954868679756480528) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 1130511270421233712) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 13959299128) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 963853888912908312) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 6715389547731715719196) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162629) (lf 131955623329876) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 6493920521460625080328) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 1144013272338382900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688721) (lf 98966650126366) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366625961301253300994070) (lf 936833944040112140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16510779624) (lf 8781388846397831544844) (lf 16510779624) (lf 16510779624))) (node (node (lf 7822230220957885309074) (lf 1143997876691730448) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986125593821334) (lf 9371864818334892130348) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603743) (lf 13153894427) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 891794094777892884) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 1144037459110920208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 7896161325630509187124) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 138001997414456) (lf 15638257863) (lf 15638257863)) (node (lf 3539291) (lf 15570108504) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 8855247889082935050268) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 1130480481410842632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074417) (lf 738665109437841416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 131954281685164) (lf 9371810767442782191646) (lf 131954281685164) (lf 131954281685164)) (node (lf 1549287205854937112) (lf 747682759824424974) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1148555360443547838) (lf 666610813934665742) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615582834823) (lf 1008893184392282128) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 8264952088618760306734) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876645) (lf 16510050422) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 792716003695263766) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459918) (lf 8264916047727113371672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953551024) (lf 8265060179407863906358) (lf 12953551024) (lf 12953551024)) (node (lf 1908965) (lf 138001863344196) (lf 1908965) (lf 1908965)) (node (lf 3309933) (lf 792723698129174564) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 7822338307344378200092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079633) (lf 1130511267736879112) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 882780298319167496) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8855446048566051340318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826971) (lf 10403086356) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 130851414065166) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 963865983540641808) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 8855355985369596788782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 1130500274633703462) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 11140530214) (lf 3195205) (lf 3195205))) (node (node (lf 1026919682161262724) (lf 7822239225953552613400) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369674949) (lf 8265060184905422045248) (lf 15369674949) (lf 15369674949)) (node (lf 130307900154029) (lf 1107994370387132486) (lf 130307900154029) (lf 130307900154029)) (node (lf 3416479) (lf 936839987327336486) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 116561319460880) (lf 1062977062656868408) (lf 1335431)) (node (lf 3825524745) (lf 9371909843336049639448) (lf 3825524745) (lf 3825524745)) (node (lf 15637979273) (lf 123158993305676) (lf 15637979273) (lf 15637979273)) (node (lf 140203773485231) (lf 76974940848136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42333143965709) (lf 954870335063883822) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 1130484879725854732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783975) (lf 107761535320076) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657349) (lf 1144037463741677664) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 9371765739143089799212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804045) (lf 1071941933532561430) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 96766955749396) (lf 3375385) (lf 3375385))) (node (node (lf 10268868744) (lf 13690830864) (lf 10268868744) (lf 10268868744)) (node (lf 4362592311) (lf 8855256909476329340980) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 138000521166896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 15972810808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 1144021517937393688) (lf 4630814725) (lf 4630814725)) (node (lf 7181033515) (lf 7895981168451274506268) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 139652339056726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194665) (lf 91268592222216) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828892453707908) (lf 1144014371850010678) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605713) (lf 9371756724247253647390) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804116066455) (lf 1130531059214909452) (lf 135804116066455) (lf 135804116066455)) (node (lf 2015464) (lf 8707655913298387664908) (lf 2015464) (lf 2015464))) (node (node (lf 1237015) (lf 819740897712504848) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 139649520484396) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587295) (lf 16845946950) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 8707800032884510294036) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651873428) (lf 6715317487938654404632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 8855401024664405458996) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 127553751547960) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 16509747288) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 4764917767) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 100066027552796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 1130484879457419272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 8707601867903835865096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361898505) (lf 954875276826345539) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717953587) (lf 8855355976573503766558) (lf 7717953587) (lf 7717953587)) (node (lf 761939) (lf 85221681070094) (lf 761939) (lf 761939)) (node (lf 1040481) (lf 675618013189423118) (lf 1040481) (lf 1040481))) (node (node (lf 118208171532435) (lf 819749693805658128) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 8264961095818015064110) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 792723704772952100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 91270471270436) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819)) (node (lf 3309935) (lf 1044925280483213348) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10268778631) (lf 878297596391964716) (lf 10268778631) (lf 10268778631)) (node (lf 26941189316623) (lf 9371864809538799108124) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 1130517864806744072) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 1062924286098341896) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 95669054717996) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 137998641856532) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 8560027918612425900046) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 819754091852234768) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 1130511269750145062) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 129753513033766) (lf 3342661) (lf 3342661))) (node (node (lf 6912598055) (lf 7822284261949826400280) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497500845) (lf 138004279394392) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539325) (lf 1098969576328593446) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 107212987154448) (lf 1044931877552980016) (lf 286725)) (node (lf 1035927981531652258) (lf 112160387203096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 8265096213702441074752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1067481769849749676) (lf 135250333057112) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 8265096193911231774748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 1062934733338279944) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 5534689831825006821388) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 963886881576763476) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 7527082324569524437036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794717) (lf 1071941933398343700) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 9002758783581515202574) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846101) (lf 1144013269854748688) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 8855392014166615818286) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 1130533259983028262) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 114361021104176) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 131954482479120) (lf 1071986461069115480) (lf 1335443)) (node (lf 7046832165) (lf 7084261378811794538524) (lf 7046832165) (lf 7046832165)) (node (lf 127557309087880) (lf 8265105227498765598796) (lf 127557309087880) (lf 127557309087880)) (node (lf 1144046262788341934) (lf 78074452492296) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049483) (lf 12080144436) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 7084333437505344225310) (lf 1450033) (lf 1450033)) (node (lf 1098999269653250196) (lf 792718755963994124) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 130851279847436) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136316053) (lf 774702701744422928) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 8855301941074556616748) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 11007123492) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 7305649324896429572116) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 14362001424) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 1071953478740197424) (lf 7986864231) (lf 7986864231)) (node (lf 3424599) (lf 13288276038) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 878297595318222876) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 9371909876321398472788) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 9127526408) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 8855256897381701435422) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553853078) (lf 1130537656284774412) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958573) (lf 882782498684698636) (lf 958573) (lf 958573))) (node (node (lf 84023517546404981246148614) (lf 1144000075715018768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8265105209906579554348) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958095056) (lf 2056280) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 10067050518) (lf 3359023) (lf 3359023))) (node (node (lf 10551960965571011592206) (lf 8264843990133075312664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 105565330604086) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 138005084799032) (lf 1908841) (lf 1908841)) (node (lf 3309923) (lf 135256305746036) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 105563585773596) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192721) (lf 747682759421771784) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919390896) (lf 747672310840082440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44533509398537) (lf 1080976073842098252) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 936833944174329870) (lf 1810643) (lf 1810643)) (node (lf 925793) (lf 96766553096206) (lf 925793) (lf 925793))) (node (node (lf 118209782145159) (lf 1008900880973791248) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 7822284274044454305838) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 114360215797796) (lf 3375425) (lf 3375425))) (node (node (lf 3557138469) (lf 7822230218754297856024) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 108862053744710) (lf 7584194605) (lf 7584194605)) (node (lf 3277175) (lf 1044925280483475492) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1106053) (lf 107214597963792) (lf 891820483057057848) (lf 1106053)) (node (lf 3288653861) (lf 9371864807339775852568) (lf 3288653861) (lf 3288653861)) (node (lf 15637995717) (lf 8855401031261475225664) (lf 15637995717) (lf 15637995717)) (node (lf 69826572574767) (lf 1130537662458789992) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7453250302387237781643) (lf 1008900880973979692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 8855401011470265925660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632900) (lf 1098963530357309448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 675616913677795340) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 1144030862041055299) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 936826793187803150) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028832560988168) (lf 1008906378532012048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 9371909855430677545006) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 96767425577008) (lf 15638241445) (lf 15638241445)) (node (lf 3440973) (lf 135251742343216) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (node (lf 3825606665) (lf 8855148809891132719132) (lf 3825606665) (lf 3825606665)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946257) (lf 639585917635510280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112710479093893) (lf 1008913530995081268) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 8855220868584682405918) (lf 3288719377) (lf 3288719377)) (node (lf 65426915254295) (lf 1130511268005314572) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 738667310608580620) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283269) (lf 10200743952) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 7896125292435443646508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 16845766704) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 792714902036152340) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 1008922871206674448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 107762541953080) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 13959364688) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 918823944650850332) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 9371729701549977747484) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 9372026971011221946454) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107217) (lf 134149546344456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95668115988618) (lf 1080969471201927232) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961004) (lf 7822284265248361283614) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348761) (lf 1130485979371716622) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884494345342271550) (lf 8781713105571002810380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 87421443301511) (lf 819741997224149008) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 9371954890327439704108) (lf 516147) (lf 516147)) (node (lf 15101313232) (lf 16846258284) (lf 15101313232) (lf 15101313232)) (node (lf 3391797) (lf 135249997512726) (lf 3391797) (lf 3391797))) (node (node (lf 855771350710796430) (lf 9371657641756916432920) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567420) (lf 9371810780636921724982) (lf 12953567420) (lf 12953567420)) (node (lf 1908967) (lf 1130512371275055172) (lf 1908967) (lf 1908967)) (node (lf 3309929) (lf 8560036937906308562980) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208417415) (lf 963857187447791646) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206733) (lf 85221278416904) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 792708304966385672) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605734408) (lf 14362001475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 9530179598) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 864786790262095888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 7822338317239982850094) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 130852890460196) (lf 3522881) (lf 3522881))) (node (node (lf 810742502000967812) (lf 7084369463003828371480) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940565910645915652) (lf 9371954895824997842998) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016382146554406048989228) (lf 1071965573368102982) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3219847) (lf 8707655927592038826022) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 548880) (lf 1044943972181000248) (lf 1597573)) (node (lf 3825606695) (lf 139648178307096) (lf 3825606695) (lf 3825606695)) (node (lf 15637995657) (lf 9372026958916594040896) (lf 15637995657) (lf 15637995657)) (node (lf 140203907735783) (lf 1108016360619688046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15944059559941) (lf 1144021519279570988) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221927) (lf 7084324430306089467934) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 698136016963354636) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783987) (lf 91268860657676) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 1080987066810892384) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 100067101294636) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 891797948437413910) (lf 15101305045) (lf 15101305045)) (node (lf 3490065) (lf 82473304375316) (lf 3490065) (lf 3490065))) (node (node (lf 10268885140) (lf 1008911876090232848) (lf 10268885140) (lf 10268885140)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 720952) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 1080971123154092056) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606016802824) (lf 7084324429206577840156) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 82472499068936) (lf 7584211025) (lf 7584211025))) (node (node (lf 918820095354028164) (lf 1144013269854871604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477613) (lf 7896017198347805163550) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 85221547114508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510779624) (lf 9076536751577721241612) (lf 16510779624) (lf 16510779624))) (node (node (lf 7822230218758660702340) (lf 711654505045000208) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 117659287601196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321375) (lf 13154607172) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 7674728321559367811092) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730837) (lf 1144046255204073488) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 8855392017465150701620) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 114359611818040) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 15838576728) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 1008895937198424092) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 9371756723147742019612) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 698136016694919176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26939175854093) (lf 13690830883) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 112160789856286) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977304) (lf 1130494775464869902) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1148555359906676926) (lf 666610816082149390) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118207768879239) (lf 1144001175226662928) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 7084369475098456277038) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 16846340214) (lf 942181) (lf 942181)) (node (lf 3408183) (lf 8560081966206000955414) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140077751713934) (lf 9371720692151699734552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 8855355989767643299894) (lf 565315) (lf 565315)) (node (lf 1974505) (lf 1044942876092203076) (lf 1974505) (lf 1974505)) (node (lf 3162479) (lf 8707655926492527198244) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1140924423) (lf 1144001175226966046) (lf 1140924423) (lf 1140924423)) (node (lf 8707709976289488486540) (lf 7896125283639350624284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430988) (lf 891797947497889800) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880243) (lf 936823494652919816) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 9371954882630858309662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 135249460641806) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1008901980485435408) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 91269867438118) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 114360350015526) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 8855355995265201438784) (lf 14295801989) (lf 14295801989)) (node (lf 132507057823949) (lf 1044949473161969744) (lf 132507057823949) (lf 132507057823949)) (node (lf 3441021) (lf 91265371144230) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 117660831105040) (lf 936856480538820676) (lf 1597575)) (node (lf 7046897703) (lf 9371954879332323426328) (lf 7046897703) (lf 7046897703)) (node (lf 15638077577) (lf 131955086458956) (lf 15638077577) (lf 15638077577)) (node (lf 140203773452463) (lf 630578718380752904) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42334217707533) (lf 1080959579020197934) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 8264916051025648255006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990909030104334484) (lf 10403020812) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 114358605185036) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339658901) (lf 1144046255204073539) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 9932570644) (lf 3408153) (lf 3408153))) (node (node (lf 237595) (lf 1008918473160097808) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1044931880975925296) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 16509747256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 878288799225069596) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8855211860285916020764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695761) (lf 96766150443016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 1144014369366499382) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 7084369466302363254814) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951430) (lf 1062934733606715404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1999080) (lf 882782497342423052) (lf 1999080) (lf 1999080))) (node (node (lf 30238650343447) (lf 10469212176) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 7896161321232462676012) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 13959913552) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 90170020102166) (lf 3375405) (lf 3375405))) (node (node (lf 990895282651873420) (lf 7084252369413516525592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 138004279394360) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 129757942218856) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 810734798842003486) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 7896026204447548293148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 698140414741495816) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 9002749773083725561864) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398543) (lf 954875284275494988) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282405043) (lf 116558836432926) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 882790748645785614) (lf 778323) (lf 778323)) (node (lf 1040449) (lf 675618015336906766) (lf 1040449) (lf 1040449))) (node (node (lf 118209782145171) (lf 864785690750451728) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 8855256906177794457646) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 90163711868955) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 9371729699350954491928) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 131953610063926) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1071964473856475204) (lf 16040943787) (lf 16040943787)) (node (lf 3457393) (lf 1062939679261130788) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10268778629) (lf 819749701120606252) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 85221278679048) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1098953083654176776) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 891797948303196180) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 6494001589552452780046) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 918833285130780688) (lf 48929945346057) (lf 48929945346057)) (node (lf 532541) (lf 131953073193006) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349)) (node (lf 3162439) (lf 130853024677926) (lf 3162439) (lf 3162439))) (node (node (lf 3691307015) (lf 7896071238244798824472) (lf 3691307015) (lf 3691307015)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 1080994218402152652) (lf 138004547862616) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3383707) (lf 1044926379995103270) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 94562496643088) (lf 8560181059691454447664) (lf 90119)) (node (lf 1035923583015338118) (lf 7822338305145354944536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 8855392024062220468288) (lf 14430036103) (lf 14430036103)) (node (lf 1080994217999302828) (lf 1062977065811017832) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 8855392004271011168284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610181) (lf 1130533257969762312) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 1008922875703066708) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 98967589650476) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321693) (lf 1130534358286712852) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 792711603501269006) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846089) (lf 864791188308672528) (lf 48932092846089) (lf 48932092846089)) (node (lf 499757) (lf 9371900848231422787630) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 11811881008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 139646432993296) (lf 9003083094431732973676) (lf 1597587)) (node (lf 3825508361) (lf 7526983236581629083676) (lf 3825508361) (lf 3825508361)) (node (lf 127557309071496) (lf 8855401037858544992332) (lf 127557309071496) (lf 127557309071496)) (node (lf 1974385) (lf 6051171642093026263048) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093899) (lf 13087703092) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719405) (lf 95668115193886) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 134149814779916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 783709901133381648) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 9371810775139363586092) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 11141341222) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 9002749779680795328532) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 15033171984) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 8265060178308352278580) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 1130534360165761072) (lf 7449927751) (lf 7449927751)) (node (lf 3211609) (lf 127556637229126) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074117765) (lf 878300893853155356) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 7895990175650529263644) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 9371954912317672259668) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 127552476479496) (lf 7583965233) (lf 7583965233))) (node (node (lf 783713206178758790) (lf 13087801408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849709) (lf 9371765731446508404766) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 1107970729880502284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 8707754992490189996044) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421443301523) (lf 774706000279355408) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8855401020266358947884) (lf 3825639449) (lf 3825639449)) (node (lf 123709958095056) (lf 15570526312) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 127553416003606) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613777399830) (lf 9371648634557661675544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 7822284278442500816950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1621357445551800420) (lf 135250333057080) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178857) (lf 747687701855387684) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 7822284264148849655836) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513262256791060496) (lf 1130494775062216712) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1085498367650955440) (lf 8560036922513145774088) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10035244958226898321416) (lf 1144026463994478659) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 7896161313535881281566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810635) (lf 85221681332238) (lf 1810635) (lf 1810635)) (node (lf 925761) (lf 9529917454) (lf 925761) (lf 925761))) (node (node (lf 6715326495144419672198) (lf 1080958476085461008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 90170356072484) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 11006574628) (lf 3408193) (lf 3408193))) (node (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115702338) (lf 8855401025763917086774) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 62129722466349) (lf 138001997561926) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309943) (lf 8707908128071660404772) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1138821) (lf 107215269134352) (lf 936856480001851448) (lf 1138821)) (node (lf 3825524773) (lf 117657945423896) (lf 3825524773) (lf 3825524773)) (node (lf 13356277897) (lf 9371909865326282195008) (lf 13356277897) (lf 13356277897)) (node (lf 13503521126143666995246) (lf 1130538761970434152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1155085) (lf 1008913530458210348) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 9371909845535072895004) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762089264516544363790356) (lf 1130537656016338952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 675616915825278988) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 1144030866671910996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 9371756731943835041836) (lf 31339772796967) (lf 31339772796967)) (node (lf 761933) (lf 85222217941014) (lf 761933) (lf 761933)) (node (lf 3375377) (lf 78071231610894) (lf 3375377) (lf 3375377))) (node (node (lf 10330573028832560971784) (lf 1144014369366392848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 138000520904752) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 13153894456) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 7046897713) (lf 9371657643955939688476) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 9372026965513663807564) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 8559928836122088685576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552835717) (lf 1080962874132160564) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 8560027917512914272268) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641530511650192507012) (lf 954846689523597328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161190) (lf 8265060173910305767468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523603999) (lf 1269816) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 7305703368091958116372) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606868) (lf 1144030862041055248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 131953475846196) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 138001863180344) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 129756331606096) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 918820090991370268) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 98966515908636) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 9372026976508780085344) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 135249057988616) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95668115988614) (lf 1080971125838446656) (lf 95668115988614) (lf 95668115988614)) (node (lf 131953275027628) (lf 8265006123018195828766) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332287332377) (lf 10403037198) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678942) (lf 5534689832924518449166) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100615985504407) (lf 864777994168942608) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 9372026947921477763116) (lf 516139) (lf 516139)) (node (lf 15101296848) (lf 15973179502) (lf 15101296848) (lf 15101296848)) (node (lf 3424565) (lf 747680005273993238) (lf 3424565) (lf 3424565))) (node (node (lf 999886538786652302) (lf 94568200896536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304816) (lf 112162400469046) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175145189) (lf 936856485035114564) (lf 16175145189) (lf 16175145189)) (node (lf 3195245) (lf 8707610890496253411364) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355901063) (lf 963877533244899358) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 137997836550152) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 792708307113869320) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 8855401012569777553438) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1130534357884059662) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 127552879132686) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900678) (lf 918829986595848208) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 7896125293534955274286) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 7527091320773662916632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295867589) (lf 112163071557696) (lf 14295867589) (lf 14295867589)) (node (lf 132507057873101) (lf 1130534361642156102) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375485) (lf 9002803832771928522790) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 1597456) (lf 114355115524152) (lf 1138823)) (node (lf 3288653833) (lf 7896161310237346398232) (lf 3288653833) (lf 3288653833)) (node (lf 15638077637) (lf 116561923440716) (lf 15638077637) (lf 15638077637)) (node (lf 132507192058031) (lf 1130538762373087342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740152582149) (lf 11678277678) (lf 24740152582149) (lf 24740152582149)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 1130481581190922252) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 96766418878476) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 1080987068958376032) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 85222218203158) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 6493929535256949604372) (lf 3195157) (lf 3195157))) (node (node (lf 84122707067016) (lf 1080969471201902608) (lf 84122707067016) (lf 84122707067016)) (node (lf 864795044384964764) (lf 7527091336166825705524) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443547813) (lf 1130512369932877872) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 15570108472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1143997876691820568) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 123159664394326) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210993) (lf 7674521149379438624776) (lf 7584210993) (lf 7584210993))) (node (node (lf 918828891447050372) (lf 12214362166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 8264952079822667284510) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038389123694614) (lf 137998105247756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2015476) (lf 747674507715854348) (lf 2015476) (lf 2015476))) (node (node (lf 7822230220957683957892) (lf 783712100156669968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 123156845821996) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 16845930564) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 8707754996888236507156) (lf 3522847) (lf 3522847))) (node (node (lf 846763051944411276) (lf 6346382606463792283672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 9371900851529957670964) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 10402594872) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 15972810840) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 7084369465202851627036) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 1130481580922486792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 738665111585325064) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898509) (lf 13690830915) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346960920) (lf 792718756098211854) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 9408965512754617893054) (lf 82472901722126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782161559) (lf 783720896249823248) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 747687700647411739) (lf 827427) (lf 827427)) (node (lf 3424567) (lf 936831191234314262) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 6715398552731947221016) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1130531062973005892) (lf 7449976939) (lf 7449976939)) (node (lf 3244399) (lf 882795691481956388) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1677860873) (lf 1144021518340046878) (lf 1677860873) (lf 1677860873)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 74772696727560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9372026940224896368670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 1130500273425743892) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 738668407972724750) (lf 3326211) (lf 3326211))) (node (node (lf 31337759301653) (lf 1080959575597105168) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 137999849816102) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 11140792358) (lf 3260741) (lf 3260741))) (node (node (lf 3691372583) (lf 9371765728147973521432) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057823917) (lf 1062963871671484496) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473789) (lf 1044926379994841126) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 123156241842192) (lf 1062957271447437380) (lf 1204363)) (node (lf 7046750217) (lf 9372026936926361485336) (lf 7046750217) (lf 7046750217)) (node (lf 127557309087940) (lf 139651667968076) (lf 127557309087940) (lf 127557309087940)) (node (lf 1144046262788374758) (lf 630578720528236552) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 42334217805837) (lf 1144009973803499566) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 8855211861385427648542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 738675560435449868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 9395961868) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525703317) (lf 1144046259834699888) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 7822284272944942678060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832738461) (lf 1130537656955863062) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 9932832788) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 1080976068271767568) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 7822284277342989189172) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1130531061630828592) (lf 7449944167) (lf 7449944167)) (node (lf 3539285) (lf 108864805060676) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 9371720694350722990108) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 139653010145376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695729) (lf 9127264264) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 25840603766799) (lf 918839882200670272) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 7527091324072197799966) (lf 4362477585) (lf 4362477585)) (node (lf 999917328870719638) (lf 1130533258238197772) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 936825693676175372) (lf 2089211) (lf 2089211))) (node (node (lf 47830836387863) (lf 954848888546885648) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8265096202707324796972) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338137) (lf 16846028880) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 10066788374) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 7526974227183351070744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 8855446060660679245876) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 138004547862584) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 864777994370547742) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 8264961085922410414108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 10402988040) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 6494001586253917896712) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175837705) (lf 963882476215304227) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 1130511268139532302) (lf 778315) (lf 778315)) (node (lf 8523751521) (lf 8559964868217642598414) (lf 8523751521) (lf 8523751521))) (node (node (lf 100615985488007) (lf 918828887084204048) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 9371765740242601426990) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 90170355810340) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 11006312484) (lf 3440955) (lf 3440955))) (node (node (lf 1400995) (lf 7084360455804573614104) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 139650191573046) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 1071946878650089508) (lf 3482023) (lf 3482023)))) (node (node (node (lf 83572078723204) (lf 864785690951942188) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 137997836812296) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 936823495189987336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15944596496403) (lf 17046683715) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 1130512368053829652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 747675607227482126) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 12080021520) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 139649654702126) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 135251071254566) (lf 3211591) (lf 3211591))) (node (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387742274) (lf 131954281152576) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1080994218402152620) (lf 130852286480472) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3441023) (lf 8707908129171172032550) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155655) (lf 107213926793232) (lf 1044931877553242160) (lf 155655)) (node (lf 1035927981061849222) (lf 8265060162915189489688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 9371900858127027437632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1130533264412213352) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 954870334929666092) (lf 11476787339) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 9371900838335818137628) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972254741) (lf 1071941932593037320) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 7674512144379207122956) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 1008922871206674499) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 10403102742) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7674638246268285353998) (lf 3195149) (lf 3195149))) (node (node (lf 10330428896601853558792) (lf 918834384642424848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499741) (lf 8265105211006091182126) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 127555160834096) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 139651063988240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 86871887822876) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 6124958618387998687240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 1008905283517022260) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189365777) (lf 7895990176750040891422) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254343) (lf 85221546852364) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 135249326424076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670533) (lf 810731499300257808) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 16845684774) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 9076536755975767752724) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 16107044880) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 8855355988668131672116) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 1130537658700693552) (lf 7986798663) (lf 7986798663)) (node (lf 3277145) (lf 130855172161606) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 819744752848519196) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 8264925057125391384604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960662733) (lf 8855446079352376918102) (lf 130306960662733) (lf 130306960662733)) (node (lf 111225344864161882050265136) (lf 129751499767816) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 86871016292486) (lf 954868679756505152) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607919) (lf 7527136360068471586846) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 1130538755796418572) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 936825694213242892) (lf 2089087) (lf 2089087))) (node (node (lf 100615582834835) (lf 783713199668314128) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 9371909854331165917228) (lf 4362543129) (lf 4362543129)) (node (lf 15101313244) (lf 16846225512) (lf 15101313244) (lf 15101313244)) (node (lf 3506479) (lf 129752439291926) (lf 3506479) (lf 3506479))) (node (node (lf 10551960982613777399822) (lf 86871619387416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304816) (lf 7896071254737473241142) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175145191) (lf 138005219033144) (lf 16175145191) (lf 16175145191)) (node (lf 3211625) (lf 7231871364596804927524) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 7896071240443822080028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884082704) (lf 792718755695558664) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1085497268139327664) (lf 8707610875103090622472) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10035389090457605750796) (lf 1144026468625399884) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482805) (lf 8265096195010743402526) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 1044920335231418382) (lf 2056413) (lf 2056413)) (node (lf 794689) (lf 107761669537806) (lf 794689) (lf 794689))) (node (node (lf 7895918115861830975622) (lf 1144008871808172048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 8855301942174068244526) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1044925283906158628) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 127554355527716) (lf 3440961) (lf 3440961))) (node (node (lf 125906229502117) (lf 8855247886883911794712) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918561476612) (lf 9371909859828724056118) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315693613) (lf 1130531063107223622) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 792724797640802342) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 112163272884240) (lf 1062957271447273528) (lf 1204357)) (node (lf 2617548809) (lf 123155503644696) (lf 2617548809) (lf 2617548809)) (node (lf 15638077639) (lf 8855446067257749012544) (lf 15638077639) (lf 15638077639)) (node (lf 140203907735787) (lf 1130537662727225452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944059559947) (lf 1080971124496269356) (lf 15944059559947) (lf 15944059559947)) (node (lf 105015240155303) (lf 8855446047466539712540) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726248130400632852) (lf 1107970729612066824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 8707538819708075819020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657363) (lf 1080981571400237142) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 7084369473998944649260) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 137998776074262) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 1044913185855307790) (lf 3408145) (lf 3408145))) (node (node (lf 84122774184073) (lf 12885426192) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 9371954891426951331886) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 882802294390292528) (lf 15906676933) (lf 15906676933)) (node (lf 3539277) (lf 13288128568) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 954846689523949592) (lf 2483101701) (lf 2483101701)) (node (lf 7046832137) (lf 6420241642551826022428) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921869) (lf 123159530176596) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211049) (lf 81372987424776) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552966797) (lf 1080971125033140276) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622097) (lf 7527082316872943042590) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151174) (lf 1130512367516958732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896681) (lf 8707601870102859120652) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822122132367603810436) (lf 963853888912556048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 8855355984270085161004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 2056248) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 792714904183635988) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606860) (lf 1080987063388209168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 108862053597240) (lf 16577798375) (lf 16577798375)) (node (lf 3440987) (lf 135253889826896) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 8264952078723155656732) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 6125057697579801018376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 783713206178758790) (lf 1144019866924638272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131954281685166) (lf 8855301933377975222302) (lf 131954281685166) (lf 131954281685166)) (node (lf 1549291054346977364) (lf 738675560569667598) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1148555360443678910) (lf 81373390077966) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118208171548823) (lf 10603446288) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 98967723868206) (lf 417835) (lf 417835)) (node (lf 843877) (lf 16846274670) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 792716001547780118) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459926) (lf 7895981166252251250712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567408) (lf 7896125297933001785398) (lf 12953567408) (lf 12953567408)) (node (lf 16175145189) (lf 1130517868833275972) (lf 16175145189) (lf 16175145189)) (node (lf 3244397) (lf 9002758795676143108132) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13356032135) (lf 1008913529518686238) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 112160655638556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353741) (lf 882790748243132424) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662515) (lf 8560081958509419560968) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 9371909846634584522782) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1107970730014720014) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 11677319184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 8265060175009817395246) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 792724804284579878) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 96768163708966) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 100065759117336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369609413) (lf 7822338327135587500096) (lf 15369609413) (lf 15369609413)) (node (lf 132507057873069) (lf 1130537660177088582) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391869) (lf 882796790993584166) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 116553870237712) (lf 1062963868517138488) (lf 1204359)) (node (lf 7046832167) (lf 8265096191712208519192) (lf 7046832167) (lf 7046832167)) (node (lf 14027366537) (lf 117661435084876) (lf 14027366537) (lf 14027366537)) (node (lf 140203907735727) (lf 5534653800828964536328) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 698139315498287116) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 9395699724) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 1144037459110920259) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 8855256905078282829868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 1130533258909286422) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 90169885884436) (lf 3162391) (lf 3162391))) (node (node (lf 10268885128) (lf 1144019866924613648) (lf 10268885128) (lf 10268885128)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 936845489918836784) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 15838576696) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 1143997876692082712) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856716849) (lf 90169080578056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918828892453707914) (lf 963870381587324982) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703085) (lf 8855247890182446678046) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759)) (node (lf 16510779624) (lf 8560081960708442816524) (lf 16510779624) (lf 16510779624))) (node (node (lf 7822230220957885309060) (lf 810733698323546128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655861) (lf 131952938975276) (lf 3825655861) (lf 3825655861)) (node (lf 14967038111) (lf 13288824902) (lf 14967038111) (lf 14967038111)) (node (lf 3408169) (lf 8781541973183208931348) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 6420169582758764707864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 16845045816) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 16375513176) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 1080971123422527516) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 7527091322972686172188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 698139315229851656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 8560027915313891016712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854089) (lf 13691805772) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187603) (lf 8265060166213724373022) (lf 3557187603) (lf 3557187603)) (node (lf 778333) (lf 1130500273023090702) (lf 778333) (lf 778333)) (node (lf 1040497) (lf 6493929531958414721038) (lf 1040497) (lf 1040497))) (node (node (lf 100615985488019) (lf 810742494416699408) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 747687708499165220) (lf 942183) (lf 942183)) (node (lf 3473719) (lf 936831191771381782) (lf 3473719) (lf 3473719))) (node (node (lf 417827) (lf 95667712540696) (lf 417827) (lf 417827)) (node (lf 614467) (lf 117659958689846) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1062957274601717828) (lf 16040960235) (lf 16040960235)) (node (lf 3285391) (lf 90165859516452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 783720904101576748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 8855355975473992138780) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1044909887320424456) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 7084333445201925619756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728667) (lf 85222083723284) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 738668410120208398) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 1144009971319816208) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 127554489745446) (lf 3293509) (lf 3293509))) (node (node (lf 3154436103) (lf 105563317338136) (lf 3154436103) (lf 3154436103)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057627309) (lf 127553751547992) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506557) (lf 1062940778772758566) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 123151745310736) (lf 8781713136357328388164) (lf 1335435)) (node (lf 3825606693) (lf 6346391615862070296604) (lf 3825606693) (lf 3825606693)) (node (lf 114362498449544) (lf 8265096220299510841420) (lf 114362498449544) (lf 114362498449544)) (node (lf 1080995317913796782) (lf 8707493781512778776584) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000833945388945089052676) (lf 1144021519413788718) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 9371720695450234617886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098995421161226388) (lf 747682759690207244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 127552744914956) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190661) (lf 702645106632753168) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 7896071249239915102252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008927826794610844) (lf 1107970730551590934) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375389) (lf 129752305074196) (lf 3375389) (lf 3375389))) (node (node (lf 1286299) (lf 1144026463994478608) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 1062946279485440048) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 129755526299716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 878296495806578716) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 139654083887216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194609) (lf 107761266884616) (lf 7584194609) (lf 7584194609))) (node (node (lf 9961448974183116652550) (lf 918841539252813888) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583703057) (lf 100066161770526) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568553951382) (lf 1071941932861472780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 76971719983116) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 1008892084880637968) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 8855392013067104190508) (lf 3825655833) (lf 3825655833)) (node (lf 6510288977) (lf 720923) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 108861718052886) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9371954894725486215220) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 130852286480440) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 135255768875116) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 918821190502998046) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 9371765730346996776988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 738675560167014408) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587504) (lf 747672308692598792) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 44531361882121) (lf 1008918473160097859) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 12765570287955020955674) (lf 891797947900542990) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8523751489) (lf 90169483231246) (lf 8523751489) (lf 8523751489))) (node (node (lf 118208171532423) (lf 11543085072) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 882795697320525860) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 107763145932836) (lf 3506491) (lf 3506491))) (node (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613)) (node (lf 3195253) (lf 1098968476816965668) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1138699) (lf 918828892922937388) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 1044909887320686600) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004465171) (lf 17047249022) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 1044920335634071572) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 7674593210272011567118) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 954862082686615568) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 7896161322331974303790) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1130531060959739942) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 11811618864) (lf 3227975) (lf 3227975))) (node (node (lf 127005875364007) (lf 8855301930079440338968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762288046086) (lf 139650862661696) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8855504637150434525356) (lf 138004682096728) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506559) (lf 882802288551723056) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p26657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4132393c72706a21ef43af514382d6007406450a58a6a42928a0c5b50bae15da89fc07d001a0322849c1db0652424a302c51d0c091e663f8879886670f4c2be83328e431c841e2513987aa44e289ec06f20fd0fae1e983eaa277167c200420980d6076c1948208a27312a42015137810a13f289ac06921011f363f587cc8fab1f843ea513384a2160c21b91208eb31fec3ac8350a2630ecc1e6512fa24a4472895d12b00ed44b62c485d70c9217fa895c7050ec21e141ffc3d507fd41de2b6861e8aa70f4c0c185528fcb0f4c2a9477183b641da198c6a30661128e01e807c893f127c27184a28aa7121c01b84d10f4a1ea43f587b30ee21f941f585530d2144a635184c0a24f1004892c0bf0e161dfa3f4c51b036d1c5e2ae861e828713cc27684ba81db00dc24380ed07d6050c3b787e90e2d448e3b884870fd61e9426a51218baa17aa88fc2912139112e2b4856b004d1106225844109f944762d28400a23705540cb51198c3a445e3498576a22b01542d347c18fd61f042ac44078d46101a864d0c900ed444e3c1860d0f661f62888c27b0c19443e32485ad0c3d4436389872ca21709141b850c9a1921dc2103c1db040d169e1ea85a7094e100a884c2932139441e1df8539039d130e1e98585090a0faa260c4c109d6130a882c477097d440e33585930aed0cce24383ea86630cc41ae8332a20300ec86f470b8fc21c2a87fc00f0016059287ec00b02cd0c2634d869d02d10c1e1848355060d43ee28990f98a5e151283bc06f20ed43de08e851b09393c6e01d807d002a02d20b6c16d1e3606047c9416d82fe061478e416982da005c0b4509f8d3a427a87ad0f521ee3d9c1128f94a1ef08a41188f5ca1eb391471e82271c6d43ce0ec804503d527ae1a28337068227aa878d0f11e3a3e4c0ba8f42a1e343c478d817d1e2543c60c181771e7943be077812ca08b11c42a54605803a029482246018c0a157430050ed8fea1cfe3ee873ea1d708dc14450e9810602c2873c3b5065543960778166a1c7118c2308c18a1c303bc09950df810602d2104c5bd041142ae1d790aa8a9b0f6c289851507f1152e2a684e10a951ff63fe87558fce1d520ddc19f0375437604180b2a1b711e433a47df8fd61f7a86cc083018d435e0ee823f004d43561d783c6a1a700642bb50d18b5610061ea8400a19f0f5402d8402a19b0b6c1b850cb83b616e42bb50c98fd61c023bdc77b0fd21bfa863c23d053543163f9879b8fce1e6a861c5770d7e19c427e43e987a60fa21fec3d507f943063f4877aa17f42fc8608f7704163d9a860c223042e3d6285fcf5b1f0e08447b750bd89d213ec2284921925e24a40a089208cdb1afc33650bb87a615f41f4426384c60dc2336c66d09f942e685c80e101a63ba285cce8101b63a6a85bc0ef025d02e629c83bf0da502de05b800d017142d622f80e68c470edc31150b38a320fb422846ab8d7a14d435586d0a16306741d1813b038942be2e9846d0ccd073e0d081cea15b14c485450ab847a0b0c14f50a98d7a0ecc36944b389661bdc39746ed95e61b5c57843d187a2304436b8c0e87a31b9436d8c4c826f0b1c32f41318262003c09b43cf87a20d4c1e746eb80121bb437544b980da12e2853c6bd0d261b442758674a0bb0b0c82e471d8fce1c7225cc3dd097216ec20350a5877a1b52851c1db040942860ed85bf0409427e1dc86ce892b194c31044938926125427e509d83b616cc102509b85c60dc284cc6870d6d1e9e16d832c8de31bc43d384d08dab1af436a4ced83b60802086c3db03b201340134007888619642394001800e000408647d38fd21f4a675cced19d613f23bbc7b30eed1c5632d82ce821b043438a84d08117069404550978fae1e9a844c5b70b7e0a72395d0890e55425635e82090b7216f436a50938b7a081a848c1db0411423e0778164a11b11ac2a250318a2e40c2845c393037142263fd87b4a10f049c08b80268243044c09080268373146c0dc50858a32126a841c5bb21030f74203507f87ba16fc2035073833e41ca83ec1db0b7e082283dc38b079541c623b84a0a0d71dcc384c7e10e111f3e0cf90708e9f1f843e74715a0d61c5237ec6fd0e9d41e63f58770a0ef16fc10350758f9e1f843b9479f8ff61e7a3d1c7130f6d1cf63f8873c8def1bdc3d150738a3a41c61c681baa0df1344836c77120d71fac3d240af8a3a02ba834c74d0fce1c8a367c6bd0d9d419e3b887eb0f8d41960d081a5018d418e3a687e70fe5418611e829ca0bf078c7ae502f8ace15b430e47f78ab6157430e47dba05e1fda37cc6f90fb541761c583c6a0b702ac0dd505983ba077c1b85057847a09ca82ac2111ed9410e1cc9042a0a71be438880e68e431d94389c7f10e411bee37d871283a3030c0e8474b8fe21d2a828c3df07c213f2827c4750965413616d904b847a0e3c1b85049833614440d650478722046c8135045837606dc1c88132a0870b5418d4623834205340e746218c42159431140cb81960054066476b8dfa1daa0a8c151032d1d163ee87448e871fec3a1504181de009a81fc1a103a140f623b849c8fdf1fc43f7503b8ec640e63fd872aa06f1ffc399c7bd0e6540d61aa832ca0670e241e340af833e02bc818c393037540be37d8726a05b066c04b81af2057039c814c7210fe21c3a0dcc19f023a06e2813c19f0371) (q (ReplayFast.packedGroup 6 0x47de23b84bc863307d418c51f585920f3a8f9c123060947c60338026a3df1d143ab43c7875a0f1a8f6c5330c4547ae08181aca3d3137421e51e78a62475a8f2c129204d478e2f48b36a3c31e6c24551df8a2e457a8eec2d50eb1476e174825ca3b314bc2a351d1a3a210ea283c37d0a0e027408581b0a3af144c2a351d58b66080a8e9d1cf030d47463c68724a39f1c4c38d51cd875a40ca757c04903d5387e70f8eaf044a3b028e5c58b03d9472628b87cea38f07b40f5855b0016428a8e2c5170375470e1d683caa16b026c05e82a7038e42d48e0c7110e6146fe0c790e487d7060c243803720de0faa8dec58b007e07ba820c065208146ee07980268f57019c3d551b98a621b423bac0670ee941de2b39076a36f01140f751b58b2a07b28d9c537207d19be33782e4a36301242ca82ff03e146be2cb804d07f146b614882cca0cf419c1f451ab809a460a8d4c58707d1416e2c3905aa34f10a42ee51a585b60cba8d1c65b05a146860359182a33f00ac068919d80a2436c3bdc77b00ed466e3cd875ea33316540f8519785b60ed4197519589c212fa8c9c38f20ad46460a480f8a31f00fc0309182a31b162c0f7454589d615128c5c48707d5462602f807ca30f1a1c24f5185831e01f28c1c5b30b16081c85181f10f7a07ba8c0c59703e145fe1af8272a2fb165c0f7517b84ce07ba8bcc66909521bc63788780a2c300fc0f5513980c201f2066c2910199424608d845987221474813445388a6139422c4f25806e3c923eec5f70cc11eae14c85b921211dd614c87dc8d2345dc3fd466980b244e2261c66909861a443d5877488cb119476f507f806a10cc83f51258eb61eda83fc4670f261e4483c90c120853dae02b90db04fa44927afc5bd21453c9e12285768aa31544233458f8f8e1712232c4651ec9125e24b83f888cb3d7c83f83fb0b1e0f8c20e84651ec601848b090350fc21ecc7b5817121b61e0479390971e2e063c89984d30ba6118c61b4f5f9ec614fc2a589a48b1f163c7af84191ecd163e83f8f6307f611942e1841d0b3e015c20090c10f8a45b43c09097008201848bc9161206a01f47b4844d04d602dc0b8858f07f20474241819309a2424c2538f6ca2f345e41168f5ca2f3167c02b84010efe1e548bc86310a7e11a28bcc0611ed61f847ad45518b3a1e443ca87d30f9218342a885c4a0ff41fc7b04f3b8ff610cc79d5177a0ce171283fc46500c241fa8b9c3b1079945be343849888cb3d642328f5b04263d728aad1550ff541ae2c18081006a0944050906b07d145ae28e915ea17710c485d506da1763cee8aa846689ab135483683e688cb3d648b5846522ed3c9624383e688cb3d947b1805b0f02425c8bc8f250826119481a87b300be3cec899853f09a605f47ae44659ec6016c3bf879522f23c948b98465085a10cc2188e911ed209ac78d4f259eca016c3c090971e493c9e3c090970efa41e401b848709aa117c1f34f2582e23c940c78f3b095245ba792c53f09aa134c2428487094e3c943578f26a2f310647af5177a2d6104c7b0517582762f5a8b9c53f1ec545c62bd85c4a2df14fc269516d8af218ec2e2516b9eb23d9c10d8f5ca247448c19951698b6e42028b3c513093545961df91638a7240fa3fdc0350ff5458606d8f5aa2bf0e34813515d8762072a8adc2dd01f1456624d84f308a1455e03087e0a2ab1e543b951538e6a137a899cf611eca12a479d51038a72074a6b1c42b011535866b08d6309f9425683c83e6a0b710cc1f4504387d2153c20050359dbe0354748502da06a0f223fdc43321751fc635d866b0d711fae1db87e78a6640fa2a4c5310a2a15223f1c4eb09391f8614987dd8b72428a076c17701d9033603280cc8faf0e0c81647c383b642523d9c03b00f91ec602e807c8f5f18b489947ad87b6440a0d6c19b035907060ce81c0838f06740e3476d8a3a416a0d7c19b035d06c60cd81b08353066c0d441ab833606aa1f2c3d307c90f9e1e983e68ec30cd482141c9833a07220e2c19d0389070e0ce81c288070f5420141d18776074239ac76d0e691ca63b687288deb1d8437a47058ec21c12379c7b30de51ea63d987a88f071ecc3c1478d8fba1e32388c7dd0e211d363f3874c8eb71fc43ad46ef8fe21bba3c4c7f10f111d763fd875c8ea31fec3a847ab8fae1f8a11dc7e104751e563f087948e0f1fac38345598f86156226fc7b109bd1d7e3d784de8ebb1eac26f475b8f5a137a1a8c75f06a11ce63ae83508ddf1d6c1a8423b8e7208ea004c6ef00111bce37980088deb1bd4004511d8ada17f23f4c19f0fd1436e02b911ca1a31afc86d405b80b6434282ec3af20b940c60cf903081f3068c07c46758d7e19d2123c1dd048d1b3635e86cc8da31af436846d38d7a1b4a101c1db040506d60cf81b4836f067c0db41bd833e06f20f8c1d903e107b60ec81ec83df07640f743f987b60fe22eec6c10bb90b960ef82e489030f8424041eb83b207aa0e6c1a10399074e0d081d2839706840e5509380d6424a88fc067223d1aae1dc86aa81731af405c507d80de41f2102c36506be0cb2100c0270ad20812066c1db019a05341005151828a009a8a7c5510c19453633586aca29701840ed829104091ade35186b6a293130c83684d4a28f018c84051458c4e1712203c3dd080d0cce01b8332a09b175c2fd47bd876a) (ReplayFast.packedGroup 6 0x13c427484f718f612ec24d8487094e2dfa656cd29045634b264bcca9195a32cc6628c9700aa330624385a684f3192c6eb90651a5233041b58361053e093c32a906b213a09e2835c955056e25d27b5c221045635726ebcd291bae318c1098c6a9baf192c12785890caa17f42b2836b06c23736832829f214535be1ac8367239637d402483048c97093c2eb864b1ade375c6e64e05a44e18726ebc5890bf9373666a8d449adf33546a28d6f049e192c2eb84f106c2367e3688d978b5a18726c7c081224d360640d84c7103135be2d6824f0bae192c1ac836b04de16440d281a3021a13a41b384f703421abc24c8d6f03e20c1443c861d032e1a6c34e816e9adf16b40ec8013223135a604e895499ab34a41178c5c99a3038c06e8cb09983035c06e8c92993f02040698f6a9907012c877440380aa100a43cc1a3033e0124097444b8bae432a129c1a3034a112a127cd291a92093c1ac836b04e613ec27484f704a621e41288c9f008200f422b849b1982193c6688dcd1c0a320a668c41b0446374a660c251086e2ca44ae8cc101a641946644cc1890e350265dc08101a6028264fc25318b9320e070895c90f313ec2748c4f008200fc01e845719a232741118cb70836381464b8ca909d213dc659849b090e2ca2129cc9b0442094a41fc5e11615094e12987d1845608546b942538456094c06e81a3034a1dd46ae810d19b236ac21b906a8eef1f443bb83e8900f031c14f464f8c9e01340208c5e8c9f31bc01f8d5e84a70dac1b0825320ca0a7a129c2530c9e201c62f8c83045e428c2d98d66900f193c1298c830442088c85185b318fd193e64d84e909f6093c020845706b20dac139825319a20104403864f1abd201e020822304162c9c21b8dd3213a35da129c4e909f606940d1810d08ae093c01f835906d609cc1298c4f042a327c85185b3045e32da129c25104a6193e21b8b2684a731bc10a8d77214616cc1178dd2849f0d641b582731bea193c1ac836b04e6068c2788361034a094c1278cd124e621e414e81db004e201c41f8cbf24ee32dc36988930d921b0c66286af198120fe1ed84371a65201e668819f107e32ec04c880690f3334443c81a50342033c0d181a504f2076c6eb4cd199a249d465d424f84a6193c1ac836b04e613ec0d1836109d2069422b83db004e076c14e8ca304f221e4668824f1975334612682511ad109e6668827d04f23612668c4fb09e213a427b8cd104f633aa651c1a50342033a129c64f06b20dac13984fb03460d8427481a50342367c6518da31ab2363c129845707b6009c0ed829d1ade21e414080cf19a9193e1ac836b04e613ec0d184e9034a193c6cf8ca324f235641298d8f1b02115a6c7cd5904a6068c0d29273086a10dc6cb8d8f07b6009c0ed8d6f082e083c633527986b20dac1398df4849f327c6498c9d04f2093c43c4df58346069493c464f8c9e0d641b58273034606946fa824f04a2327493cc1ef03b215840134df586b20dac1398df4a4e7068c0d2887f1102009a702ce05086a10c46544e05996210dc6e64df5834606944418dd7910a009a6c0c3db1106009a641cc83041608846314c839aae085462f464f86b20dac13981a3034a32ec327802703b235a412688828c9f0d641b582730c9e3604939820b1ad1193e27d81a309d206940ed802707b6158422b864f1976320c0f78d6899070f6c6eb824d110210cc6fa82231c0a088420d8c828c9f13a427d83db08ae49e4127888124f6193c93ec223196d193e27484fb07b6115c127888124f632a4218864f196149ee12783db086e10d46e682231ba6193e327863f111d49e62b083db24f20944440843703de357a93bc35906d609cc65181a3034a49dc0ed80270446158493cc1ef193949de6518217193d21e60d181a510f221dc0135275849e3272939c56103dd1bc609e81c28b4f129c37885a6a4e302740d7526f8bda17cc2bb526d8eaa1d9a2ecc6c10bb213f2935c51b0112020c27e835b037549a628291eaa30f04ac8c3415f82b2057c0135267856a01d40755265876e14dc0b081cea4c7141492f5261876e05340e5414f8a6e053c0e7425f815606f212cc25f0692096292fc383012e06ba862c5090cf61b14862925d88ea1324247525b8ada1a2a92cc3bd24af1a6c29a86d08fd304743f45231872248c292ac2a5046e096a929c6172495494608e849aa49f054c0cb524d8a62492e1de86d2a493145c8235247876648aa3a4c7510e9149161808685236d490e2de8202a48319ec17a523f875e0b3291ec3af243148ee15183cea473138c25f50378a5a0eac3479036a46f019c67652358e9a0bca919c3b3079548c608d81b4a45f16440f74f11866e3c42283c3830a0e19ec39487f9242948b63388480a4570e241e5503782821b2c81b81c8a4531d6439d825683db16440f652278d3a1b423a3c7330e8d48960fa8282a4470e348e152218712470a831d06305e5487e90a87db036115262378548a43b144c8ec521b869e0bca90cc38d0795485e1d782c7079948562f4850d0d89484e30b909ea4230d2c17a44db89b6123a907c1fd21cd17be2fa85ef0aed483619b82f4a4170b24898520985b60c12903c1230939480e28b9202a40b14c42a35203a062409c02180a3021e009a900c7550e5d47fe2dc8202a3fb11ec07c51fb8e521e728fcc11b0609))) (q (q (ReplayFast.packedGroup 6 0x234c0f08a1504d201240228029009a100c32c91ad18ba153c0288cb11bee36e465b8dd319fe061406880770e0a1de4792842d0c0132c6028823119ee329c6d58db503020ccc06890c88807234c00587e10052033c20148d3996231fc631821b18d5100e69284031b6608c46f944038806153e673823119b1100e20184fb09d211440cf80510a9e36e465b8dd319fe020421983d302fe234c537807702021c022a7c40309f613a4228819f0462153c6534d25880600a463b864f189e321c2198c7f0c6241b2691c2690cae1802678c6c90c6630fa671ccd518be318c1068c6a8fcb067c0d287e4999b09e462e4cb19962333266accd5044a08646ab4cd59ae6083c6ae4cd19b7208a46ae4879846221e2666cdb9043a35ca658c231043235f2654c2270462317a43ccc7f044a359a43bc15503251f9613580b08f23164413681ee84f309e4666887700be068c0d08cb103b6424c2d991570f2235441038d4d1a66168c18584131952350469b8167237e129c0b887e519e121de666827910ee21e4658ccb11a4921e6656803d03460d640cf836109d20d9c27b81db00c216cc3c88207065e1abc1818499026921de6668d07196234940ed80610f22104c0c9887684f332c469280611a52028413c8878996334b4109820d196133366968d45044e08b4658cd23195a34a213cc26d04f132b601f8a14995313c427b8413097521de27884f7027212f4274849b1a6e21dc6a04c9b8aca17f243bccf110ee34ca50ac269245d21de254848702ee2852420c841012e21da150c2a10599324e0d181a503b601bc0134c53852a032a49dc4fb033e13a40d280b70162011c22740cf8522033a403c52d038d033e0d281a100ce033a375c06f2141153e49d895f013a2662201c4030a9e034406a8c768a9f313c06c8cb08807314c64980df19c5094e2eb836106ce16248658697065d093e34d84ba81a702846948c9b01a60374666805d18b902860508d29045a34b2050cd45049e106c050424f849e100c12985b90a9e1bac6f98807040d1bae2a78d29045a36ca2a7ccd1195a100c12985b9214609dc69486eb01c2181c05081db0f2207cc6548dc90a9e167c02b8d8e995306940d1840303b632a40138d290dd6038427d84e901421e442288433101d32a66948cad0c86093c20180a103b61e4412985b9040e201c37580e11e7632a2668cd29195a100c05081db034606941ee8027007e088c6914ca9807e32a2656c24f080613ec27480a103b61e4422882530b72081c4038d290dd603846e984331331201e2dc85d709e20d8440346eb8806094c2dc824f0bae13c41b082070dd632dc403c6491c091bae694840304a61dd464980db0142076c0d181a50dd600fc40a80268dd7088c64e42539a760284201836b06c206940d086eb007e094c40390a28dd734a4050840319a21bac0ed879106d60d6413784fb09d211445938ca908663352654cdd30446357a375c24904f232a40ed87910dd632b466ad27d193932b6070824d0866359c6b59155195932a6658824d1ec51bae3758ca899a30dac1b084030b663732002c43300092dfe08390c490f3348c10f8d2c8f27175c8874791834606941ed8041004d1bae1268d5e880734a469282131a5909e601f8df4814309e40508c771a522dfc0d181a5044221e47b140a188060284322cd290456329a050cd29014210cc3228403045636aa322c4031a5206940d1810d1ed5100e0508d2906d6068c1ac81a5189e03842198c6f021a09bc62f824d12bd02861278d2919aa09e45bf86eb09f6068c27481a50806313c6688c5f021a114463786450f21001601a846720fe1e4c002870701411916324864518351e46639803501c206940d08c870c6e169464f8cad18a61e4c3c880cf20f21f4c13b914f07d1334669484031817087c63544039a5209e45bf81a3034a100c1108c9d10f3043420f44039a523dac6948b7f194609e46948cd108061dfc3ca88788a9f376c2a78cda90f31914233440384f2302c6948cd10456100a2a7c7751aed100e02a81a5034604340158dab042a35cc82187010f2601dc20187730e1232ec66c87751bad100e0b881a5034604346d581a107d20f9c2a78483080621e42528cf702ce05cc6865043a0f2410a6ebcdbf195b18dc2334c0b9a522dfc6058055194708ac6d74c0b9a522dfc1158daf1a520adc115824d04f233440d181a508ce1e4486084010b4a302c0868d5c981734a41248cd504f21bac12784fb09d211448968dbe8dd7130c63f4101a0f21bac08083e696ff33546a28279049e2dfc2c485d70c9213ec274840b08a217ea5bfc5d31a5209e45bf84fb09d2102c228835909e20d841e48543181608ac6d98dbf1b5636d421986370a7e30a2605c4e909e2150c6588cbf194e32cc31b83c30a7e303a5bfc4fb04f213a420584511a52313c63b8c8718de18dc21985d318d60d641b083c907862fca3e8cd5d030a3592325c7d11a5109e666a82791a89130e1158db884f3192c694824f06d60d6432a827904de32b46278b7f081e31cc64385a5034a068c0868c6f006a0dac1ac8361193e31ec6298ca3053a081c18584c3191e424c3518c5b079231ac25486350786302a261c4a70986322c8d88c6b0aa6315a5bfcc87034a068c086836b06c216cc2d885af04a6318c14e804904f6315c6478c7318de) (ReplayFast.packedGroup 6 0x2dfa378c52b0de131ee1c891f898ef0dfc8f540338066416a639c037231508ee0ea823a98170e0c60544bf870e12fa01cc039235131be02f91be98d70e1490a4c678a364792631c3b10fcd18b631685a504fa1754306476d833e1db20e8c1a103a1317e1c681b881e30bec07844038b26100a62ec04d22f9316e1d990a922821b4262bc3b1029d313e90d82549817143c93849f18a1e1c8493849e38a66151a493d0270376020c84348d385b604a418248798a1204141c381ac8fcb1a5c350926e8fa314c41dc86d08f2314543c2c46f0a851c161bb82b90789122628784888cdf1a1c24e464f8726480a325c69d065d192630b80b88c8b32d465984fc896712cc0e245d7838e470407445af8a5604f40e245a3898e413a2a9c539077e1b422a7c4e109d61a1c90344f7829a0edc19544c3853a0a7c04191f0897f14440d744ad88c2039a24bc69b0d69122604c81ae88930ef430b86ce883f1a6488b4407877e14e405c86d10c26445a18fc3bf22050c361868282863b0c7c1a5831c81e303c433744038096125a1b3c57922890c4602f80ef031e05aa187c2ab07520a22015c1a3034a00aa150c4430bf509e61e188cc84a7019c86c40d38036434a067c4f106c21b4a017c02f124e041449b402f8216041c48f402b83b2011401340299a9200a40158ccd005e08c41178d8a805f130c6cd402b8b1200bc0ec80470142006c06785af0056175c3249118805709e462e802b1b4608ac6df402b84f200bc0238c5d0142192c037802b1946364a015c5a504f200bc0238c5d0c8a00ac050804f01a610043c2870500ee00bc02380a104f23174325806700de094c244822b02f23422067c0cf04a709e4017804718ba0284035864a819f033c13c8c5d0b66192a067c589005e011c050800b03e2006c13c8c5d03b20dac1b0836709ee0cbc325806704060a7c2eb85770d0219d2023c0450f2100be13c802f18ce302c62f402f805e3dac6ac402f844a08846c540299a92100c187802919aa011c0178607005209a450a800b0cae0dac1b090650541011e014827919c61abc50a80490a9d00be32b84f106c200bc2eb8d9e805f00a41878d85043236fa014c30f09f613a40148047019e00bc1ee840b081e324c6df82251ad601142288d22819f011c014830f0d5e0c4450a8269001635ba017c029008e0c3c0178310808f16cc3f08293003601ac1298202805f033c27d84f109d213dc50a80490b52002c8848ceb1bfa37ac7098d031bb636fc0288185198100a601785b3019e0c3c0d184f106c20d9c27b81a1008e28541348049008a16a40058029040e348c21690bd1ade103c35784bb065e059c0b88c97080e33646778ce519be336c66485a3094e154a203c05101a2467c03b8de319f6372438084872129011e2d980cf061e107c849804700de101c3b8404784f213ec27884e909ee011c2448225199e1f44256441f8c0e195c067830f04f213ec278836109d213dc36a841f1aca333c6b68051089212ec0238d61193a129c0688081186e30e4305912e889335b41b084f10c0e1b542d984f700de1dc484084bf02aa1f443648a12883f0d8427886070daa195c1878225083e103c6e28cf11b65107e1878225019e09e40d184f109ee068425d8047083e01ac0b38cd91b5e329c0b8919e883f09e4023830f044a033c2444047833e09ac3f280b7008e112420f402f8b66033c187830b0ee2081c101800b00d60a4c50a802f0622193c7018cef1a3e37c40bd919f0fca3312327c5890cae0c3c2d9830b04060a4c103800b142a0c4427884f70ee201ac25e80cf09f60d8427486d30d5a15b42fe826b0912089419f8ccf095b35848cf8c9c8913343466c8daf1b6a329c0bd919e862335ac1128dbe805f033c27d84f106161dc42d982030526081c0058a1500d6013c187836109d213dc34686d5062233ac6fe8d6b1a3237ac0bd9115005e1e14382807701a21f9465f43118b660c2c103806b0ee21b2427884f7097a12241888de3095630e2244c4f109ee12f468a8d13094e30e2188c4ad18710c3e18785b304f231ec27d84f106c213a427b8c6b0622316c03590932212081c64786d5190e0c2c2d18489094a12ec1ee840b081e324c6378c770aa6315c0218c4f08a210cc3648c1c891316cc8408c73094e442464386c918710c4613c8c6b061e16cc63d835909e20d9c27b813906220c2c19b83130ee2081c6478c73097a002c35784a9142a0c0c5d4431182720c3c13c8c7b09e213dc18884890ee231cc25e84a917ad122613c887918be04e4635865718f6068c1ac819f06c20d9c19786af0d461a74645830305da122409a804b18de12145da86d71765122613c8c7b09d213dc24c840b18e612a45d4431198d631ec0be813906b20d84274836709ee315c0ca8311065e1abc645849d060a122417789e2862304e463d84f109ee1dc463984bd095227ca187c27918f60d84274836709ee318c1888c5b11a6315c0bb8c6b19c60cac0ca820d061e28542d4864f0936121c4f848d384f2234a188c2790622234e671887980922852188c2790622338c2d4c04d14290c4613c8c5718f631bc2a78ce3142a002c3578c6b18c6068c1b0836703420cb4647816f062216a425285528a9f09e41ac836719c60c1413491ca8807352413c84030a9e21e4668454f98d632a463f440384f2)) (q (ReplayFast.packedGroup 6 0x40fa8e9c4eb039d46fe8d48c6d045a32028d4cc691b1a08c46ce519f9b1a35c410c8c689c5b389471582271c593c962de8f249c433884677831386263bca8c5c05d00fa00340624f4d93922bac19f813f1e99462687f9188a2fb12fc81480e4a2f71b5c61d4b8d971a1b5c5c7516397d21b5c5f54e399c72089410c8f589c7338e41068e369c8b458c10d82191c89458e7bb82311c7145561c391d32091434e8699142a27f0be41b84edd80ba44fa710ce211db208c476e5151867e33ba8a7c2271eb1451e033806b1da9451616d869d0659450e85e8bfa8da7181c369514180be05aa897c06b0fc144b68ff92430d9d449e3cc871aa233003c0b5511783fe0a72887c29f053616e4881c061040d434e1c783caa193005405950c5807a0c1a38cc7510e3142f61e0844ca0eb0ef483a50b98d3a154a649c5f51925413e264904ea16b04ec18d4cf78a3633da853c52d216142960058ceca0fb490c83e8ced00d6130284ac2db1d2a1ef435f9094835303ec0d4434f85060d3c18b50a385260cb2850ca9b1a5a2bf20d4c08d0351425616d87bd076a1b043e0507f8bda469a091c68702460c1a2dac5b50d5941d630d86191af9101e05c860f080d1f0e5c081f517bd18261df85390f8508e611c8609051141b61bc8488a0d7138c25e506580ba01940c8505b8d0a1aea829c153080a1302821c7f518d540ee27184f308ad40369098c3c9fdb077c6c54f6b886e403279dc3bd0a7202e414a903e9e4f0d741804dd7858a375a792c06721453a561c781e70d0a0c0a226c44d0d8d0c560ce90390e860c543ac4d2d8a5a34b2363c6db1879052e0a59150889b0b9c363844c9c27414c398474181ce1bee37d87409c0b372461a4e0381960b2c7714dfd95fa32dc5234d3b9a762c526fbc14523f937d681d81c49be711dc87b4df1874e071a0d1c1a305ba412a6f5c28306430d3c1904daf818636ba6e6c1e5023e0c1a12fc12504bd372605e83a719cd33be77292371ee1214e0fa8f70889b2eac61e8cef089a35dc4298dea9acf1cfc3924d3b996e29723eec46d0fb922260f290dc90a70efc29c837b0ba6364c05c86bb0c1e184c6e686770d0a34ec1c783911ace22244298511196e1ca43fc8c6b0d8a177c16590af1b91214e05c860f10aa214c2034d3b8172184c342860f034234ea6f5cd250196174c7768ee50d721a64101821b1dc1378e81f80831a45376e29c8622810f021c6914db5a0ea17aa6d1c115024a009a6bbc5d3140f1a7435c49158a3233fa482c3ed08a511366778c3d1756368c22682a30c2e192484f8d6b06f61fe43b58db50789113616284490d32185c92584f109da13846c783bd1b26174c1bd86bd120a153c35d86770d0a24545038391023641640de8ddb0cb235dc684844d07f1376e32e846d11c235b42ee8576940f281c6bb8d090cba0f6c1fc85df24de1b142888852940f11b460c491598d62cd2482c2c508921a6430b8649213e363c1de8d930ba60dec18489150d76174c33b868718d6281c2368d090cba0f6c2ef926f0d8a14244824a07940e308c56b8c1f027a344a48acb43162a2a6c48a81411e79368e22486990c2e427c2e983bd0cca197c2368dd70d761a146d186029baf112434c8617213e0ef411e8d728f871f0c03391629ba70cec1e247178ab61c5a6e6c7ab0f8601ac0e94dc997a236cc5b74dc5811a12fa6dfc5b91b7301ac8514db586762f626d9c1f506763f9a68cc5530d3a34626b6c36506ae0dac6b64daf8182009a6d5c111004d368e1228d728ceb0b7c33a4d9f86060c14446c04903dd2226444888d0aed245658a833d13a1244e48989150aed366e2f18b2c9b270b7c34090a69b1f1a6c8524d8b85ba009a658c5f903ce17443428cb09b0b1a143594d7d871e412c82c82df0aed319e0fa8efa862b0a0c18a81c08c0b14243f786c483a314741c88c670eda409c0e88605022a009a6bbcd090016010484084229ae70a746b0829e885310a42158246927713a427d893b08a935be7708edf04223bb26afd0271abe06ea6b6d0591e4e0dc26b5c39d07322b026b3c2af05722bf26b2c0452319358603382069abf010c05a4d5d8376409c02190de9ab307d47704d579fd61b0c7f64d4da1723a547c180d51dc535162e986649a83034c2bb8021019134ee35e8539077e40fc69190590042021c2bb8d3785be0dc2699c3db07ba1072696c0bd038d34a61b89059048215da692cb79017a2b7a691c1cf207e01940644d1fa0760f1268cc539077e154c0e7903f0d3601948a14d15803a05aa689c4c91e8534366778bfa9a1310948a3841c9a0701846764cff87da113a67dc2c105722d2236ac539077e1b5267bc129037933c630d857699df1b9461d49278a36249a651c5e9194533ae12091a699cf14ac0e34ce5873a071a671c7130911337e05e8cd98276070266ac619234d33461db8370999f09042ee4ccd808a45ea664c39118cd33160a08cc18a56071265fc123093d32de288925e996731740f7803f084932c61f7859899530fb424f47c18aee329c0ff832c8cf319e43e04ca78d2e1a842bb4ca38136096a64ec45b00e203aa64bc08d01c9324e1c782c503ce08f41384c8f8136499a308c6110c2a15da645c3a72169321e0cf926a98ff015c8974605801a1812469c68711a5168e29185a286cf16741b34b7f8702) (ReplayFast.packedGroup 6 0x451c25f4f95a17a3e5294cc3e107b6126294bc04500860c0294ac0d91c753a8e3148ea29e173af473980d11e1533c630c8cf0a2334a0488c80b4a523002c097528f860a01241814253853e094c14e5281802a002c05a52798042004c05852678a5a0eac0e248078756201a922c3912285489e2f18c3aa287046c3d6923085f7450c17d921b875e48aa90acc8d0d863212614c5e91851483e12180a51ac547f61cc83c4a3d71c44933517b81764a0267dd17b1879303e67d8b210576303a8dbc71d0e5d1cee2f1873a860f11dc0f4c3ed210905760ae920e824b04940f48306a2a3171c90a510b83ba076c14e4317a4020c5a876c5910bf91b2e34786ca9e9b0b6c34286810f813816360910a9bfb11dc28c83ed0931055e0ae8157004d34de28c903c9a4b1afc69b4cf7808601141834cd1856a0afc5a44c1f8b72081a59ec00b019121be36d8af284bf14741c8825e8fdb1cbc0c4c71d031104a6343851b02511eb63e191b7060111361dc922685f70bec22687ac8f870c042ca83048f5b0bec5fd473b870a096c87686c48cd70b6c668464d869e34b2317c6770d1a1aca214c52b099247f2094c12920790c4e28685e10d890bee1e7862f059a0c4c1c8923305f50d3e399835085f70c4c17d830f141e0d3c18983911ef618bc1e58aa906ba0eb46cf8ac10ab607d419f82031ee10d3e1898391079610a405e831307223dec6fe91eb046e0bec187862f2436283c1ae83ad06062cf40f0872d0e621cbc1c2873d0e8a1d543028255069e0234839442986260bec1878a0f171e14b4189839100ea10a41e54605813617a412c442986ba0eb41828b5901f604ec858833f0e5e1c740c3430f98f60d7491542fb86260e447bd819f0cee2de417d830f0d7a0ecc89890590546193432c8d2521521b3c27084ed0cd647ac11b842910de1d0c56b85ed24f110a611b819f07221af482c85df0cee0e9c36987ed0852023404d8cf70c0a1a642f687ad08a10c3e18983911ef60c3c56f4605983e14241c286c4861f0c4c1c88f7b0cee2de417d85df23d618bc922830f0c0a023467b809b017a08dc1538dfd0b1a1cec16d83ad25221cc439787450dee0a0c0f9832d23f21a3433581390d461a843e1851d0bda06f406990e48f8730ac60f8c230a5a413a39dc0bd046e0a9c6fe8b3d0e5a1cc41c287ef0e8a1b1414185090f85181605e8237054e37f4214c38504b61cec39f90390fea071c26b86c4861f37f433b8a1b13920e1469686870e5a181450b42fb9c0a0c4c1c8862f011a0c3c35e83b323d6026c0cf8c190a3a06f423682fb08aa10a41b8430f86260e447bd8adf1c0a0c3c04d8b79046e4a3c1898f4d017a0e447bd8dfd22a20b6c1d692910e621c443a28283051207cc303832d0d5e197422d807501d1454605e8b3d0e621cbc3a287550512181c1a785d3214311b432e434f869e2f4259ecd2d19be2faa187d28f06262de47a683911ef637f4702862f169618bc18983911ef6428439787550e621d14388872d0fde023467b8b3d0a122a6c05e8677033e01d4074845b22a20d3c58a82db252a0a0c18781f30c0e0cb4357865ca52b116c046823506920dc436284e709f210d422a8b2c869f04ec0fa833f069d45461d68b1503ea4542947c2ab16f13d363179245141d38161e782a30c5e0c4c9228b7907223dec94a8681079e0a8c3178313248a2de41c88f7b033e1af41d9925720b234945078e05046e4a3c43792790c1e427c8968169158207d47a6528f8da61c349494e0595364a3c70252959bfa283c56f80bd251e4a42949c07501c94a466968c3ca51f01d4945528d846e1d0a922c391023648c4915835d24894a2e8e080e4a51302dc75052879ace096a942c1f306594a0e11b8254a50314dc0e9527f8ba61aea93ec6e5151d49ee59086e516910c4e1899142a4d70ec481f4743870a31ac8768ca282c314dc0b081d28da70e9c81c8743038e0a2429086d2a3d718bc59a517d9ace0952186c72d0e621bbc3a2830ca28f1ca48f5431387123dec1894f25812e45f2727cf25065d37f61d383a915e50c4e1c491c3071248cc1894d599cbe393c1138e648627032c3178d251bfa49ac6ac8ced24863b941899146a4f31a142bb841f0c261b3a83fc60f20fd37f65ac8b8f074a37f293bc2191dc137f65c78aa91bfa44344035275841a3b82939c09724e31c9439f8258a0cf10dc833526b9a762fac560922f8e3e0ea481c8d2c9c8b391471e8f71043a3e5290dc2ab056a2bf290ac5bd0d65481e23a84b38a5612ca901d02901d5473e8e7818ca1a7142c86950c98f6600ec86451638746175a3e4c74f0f91434e08281aca17b08447b85049857a0aac5b24f7b87620f2a7bcc01519d906ae04c81aa9c4313b4051808a8c5f42f4869862f075e2fea677c38709112e36115822f042a3fd2317d0bd21a618bc1d98bfa8c5f42f43178bfa8ddb0e1c82446758b8e1ae211dc47d0d2a1a0433a400984760022317c3cf21a60ec41d682c922c618bc0f98203248648dc6768d030b6601ac71086ed017a2e32317d0d3075a0ec416491630c5e314c677462f8592434c1d8862f19df1bb45c68c4d817a3562317c2c921a60eb405d917b171e31340fa8cef1ef618bc31986291eee3dcc7bc8269083638e28fec475096547e616d832aa3e3118421e51eb8ff21b128f2c1cf00ca)))) (q (q (ReplayFast.packedGroup 6 0x435686a922aa4d3144c93452998f461502934c49909d6151a928c6ed221a07128f9cc77221a16ba7f0c2db23e538b61de86ce835b0dfc0d64d0d9c5a34320d5c50f035537de28d925099ab0e8c7f04113822637da122c24519a9234e1c888d286d7144c4f1435986fe49a2014c36b0052177c1ac827282030f4c08044c3a216130a627c37d189d03b61e980eca3771a8c25d51878d0e4a648c3916f2376127a100c1db04010b766058b0e8223044416e53038a4a149c2918aeea6030e742d7529580d643924b4c969128d37c605e8df0a37f33bc51e51a9802a002c0584e518b7e15da720ce511c82388c0718ee8a3231a140f38598a1ab0d741a983029ff7007400780b481e703cc0974889871e09c444482729cbb39748d44fe38712435273bc21d1edd19ae0d0866a9cbb46fc115822f1b752e365c68e5c97df140427f8bee9ccb4c0c15e8fe299ef33dc86f42dd88fe0b724fdc9fb13f2132c60049fb899a131c4fd4e5f874e2d724f8c383056627c25c6cb8d1cca085c1168e5e9ccb2e3473282131ced3fb61c88fed060a0c0c0ec8da2943f147422749718132287a16ec2dd232125a64b48cc512e1390672880d701b639027facb5f147e12244b54fe3928a0acc9814f959f2a3d7217fcc5d09360bfc24c40c5801a002c0624d29871e34a27b5cf6b202d3f662f490bc9f973ec47ba821b1f2536ae0218daa9d373b947c880d51d2d395e72b8fcb1d3603447204fcb81aa036470c4fc58e56071272bcee91d02037c7114e519dc64a547c14d598136025c51242299cae3f147288211045235627e2ce570462086c6ac4e519ca208747e24e579cae3f2c10682251ab13f2e7fa820f1ced395e7ec8fcb0432395a73fce7f1fc608441148e629fc7395410e8fc89cff3f8c73f820f1ff53fa609e8f429cbb4c047f38fe904623972980d3011cde086c7355301843a086480151f980ca019c8fc52fd841a3d6a519c09914652bde9808af69b170e440cf90591b160dc257bd2fd15ee0ad44b55301857a4c027f8c1f51fe14c1698382bd26094c1e4a382a912994c161558aa2a6072a4c15a894c86330e8418c4e6da5fe39b40bf8f2ea6030aa41598954a5ff400473581811e5512be29184ae9a2b005468a52fd85560a944ad52fba54a44346625147802e002c09a4fe18a5605040e4467f8cfe451a7eecfdd0d923f8297cc39f073a2bca97bc3530da14bd61d385ae81eb068407a81d284af1cf412b525b98ba07b487984528b1b163492d85faa5e70b5496b47fd98761ff43728bfaa5e3078c5cf52efa1e63abc0da50b5874642d267dc51b03751ff667d87fd259f0e349194ef9a59e3be42bb40f581ea0dc2976c01d25d50466054811903694bae1df90b924ae05aa974d2cd19a103d619280f4a4db0e6493652a3871a3dea59ec00d167949f6006800b018d49ee94d9140a44f00fc03e5201803a005c0624ef981a600840624e2d9c5a08c477c4d0d9dea3c3c1148e2c8ffb1ff468651eb874e175a3feccfb0ffa428e1c59232981f0e8c19b82d5240103d607a8cd08ffb1ff493d87fd181e428c93e8a68a1470bec91381e31755334633982e497d33cec1e747fda5461ff459a4b4985aa2a3e1d192008ffb2a3c66882fb19f60ecc1e583cf0ffa0d54166833717d2427c34e90a2951f334417d8a8f177a2d2497092268ffb178c0f18f9703da3d72294d1eb0e490e961d2868f0a521ff418c52df8a3a046496f52e78d0e47ca69dc2bf03c6178c69d52e5874a14a2971c0bd0bad34b61d48d2c9507040c5414853866e214a970c1e3169148fe91f83caa53b0b5494e52df815606da96ec37506ee2c2296dc69525b511f634a847d09754b6e34f926ea18716ec86152d9820e497285ac72f0eaa42d296bc23706fa1bba8b9c38d22e542d616a833921694a161c086c4869f0b541a742f586720bd2174c73d0dde0ba412b4d9b8d461ad2169c72d0e621bbc3a282d3250a0a0a614cc290bc2366a614cc2916914b5619a8d1ea4db0cd493652d38b2217ea94ec37f253a4a92968d10d1b914b3e00f801901894b3600e80170191441634d9104a5970e2c8e152c986720c6a8eec3a123b94b1e07d84a0a0d341a463b52c587420b5439342f186fe040c1788c76a587010c09652c186fe4a948349240a57f0b8c19652bd85aa0bca8a6c6b9229a1aea95dc01d001e02ca365c01d016512b615884ac8a5314a436552b98bbe19dc3624a83820e2a0a94ec10b25394ade06481d2a46b0e641cf8bea8e7348d439c45b18b6215da95ac355065d0bae1758f7ea05b02ec0b0c3b702c11bd61d6869d205906260c48722821311ec23c82e481ff03fc08486f49c9f49840a68e4f09ed4ace33b86b2a56307f414d52af8b1607c2868c2e30cfe4342913d2271a750a2e01f81f0850f0a2c1a68286a55b1a8c0aa83310dd61302482c46d12093be61128ef8a55707a427990b2a4db49b43b0524182164902954c6830cfe33c2936d26d07894a9e34186baa54b0dfc285810b035949ce01e812c998b0e8c6625271828a0b9269dc09724e232da5f4c2fb172e29745f48b151a76178c0f19272a30301348c042f18e461d341785201828214ac18d920103894a8e17d8baaa5434a845cb834117914a8619b833b173d4a7e04c90bca53b41a417a529b801e005c03e51478d0615da85ec511070e) (q (ReplayFast.packedGroup 6 0x1072069c6c10d7e07642c585cb0aee235c21884330ba61b042fd88f9197a18dc6668da0809f000422786c10c4637542c5804f1bb2174c2fd404f8c4637540008dcf0d821af402786250c56365c6ee404f81a637742d2800108ce188c6ea858b1b9e113c36086bf03b211a43ca84350fb232ac3c1808300b610046bc804f00aa01642d98d6118e23444913814d018d034e23385df0c4637542c580011b9e113c360836d0d7e0d6c0ec85ad0aee004c0f780d3195609cc21a865111c5034e3118dd50b16076435f86c10b5a15dc00981f103de1dd46bc80d30002113c1b684e7199a364410a8c71244e411c44447958c4637542c580011b9e113c36086bf03b211a421a8cab199a36443ca859b0b5a16cc6ee8d790baa44423cac6c10d7e15dc2e988f888d3306c46b85c90aed119e3118dd50b1600046e781d919ba1f543bf879508d2119c6c88ccd19551f5602b86c10d7a100486d859b1bba18b62e9861c88d3036c36086bf0d7a1e543ea84690c5a37742d685770c7b1b6447f46238002373c227859f0c46337489d87830f9618f46c8885722da3762233c43501aa119a42bc6c10b2209a430146238c46364431ec22d1b59188e2778dad0462086c6388d7900ba0a449138d030c46032a2f5c2671e3515ee0008d3c899f00d499443fd88ea466c92e42798ba634ca000c27907f6000421040cd990a08bc6d0400184f200fc2678595236207bc6a380cd0afa000467c821b045a33cc67a932522ae099c6808d0519320d9c01a9066819b09e46a1803f1a8e167c6d68903043608b46bc8d9122ae44e46ee83670f8a430433490db1a22033466e400184f2350c6a3859f0afa0ccc3b7907921821f1c33485c500020ff442b8d75042e18e42bd8d8c87fb0ff46e3400184f2350c01f84cf0b2a46641738d470afa167c19990790f8e1714312876f218219a424381ef09f2139c11681830002448c29d85eb1b524c94133845708e517ae116821b10ae35c499286391b0500060c184a70002169a267c2791a8e133c6a1859f0c7a19a468e803f1b86086c1168d891b4e424c99291571c1e44e42f58e108c7b1e0c3e58dc3043608b46c48da7264a455c70783671c2115ee9928dbc899f133c693821b1a5d133e27a84e7093215ec26782790d6117ae2bd803f06b60da41b3862721b617543e387cd0c7a063c18281f103d6156c1248267229617ac64a843719b918f61b18369065e332c1488d02899f167c6a185bd2126133c3348d0f045a342c8ab914b1a36436c66544cf89ea0fec2778d43212612f42cf86bd0f021e0c84b87cb0b8a215c31e8903090a133a481cdad1bb208b4997463d8b3e189c31e8903090a37748ab8d90920720cc6974857a126343c11688571a16189c8ab8d1a899f12a462186dd099d215e68593251a2d20ce0be91788cab4a6c09946358f8e0d9a2abcdbd046232121f5d3251a9509e613c83eb0aae13bc1fd84f50d1a12ec2c586c10d7e139c0ec85d30b9615dc069802100264abc8c386351b2236642538903090e121467a91b11b4d18d627783fb09ea1a3425d8635094e08ac6db4635921e0afc40d455787d609e42c586c10d7e07642e5857700264abc2ab8d91045636b22abc2e700e218d435785572126467c322c22b042a35d22abc645045636646d38d0b030a161424285568c8b370c6db8d0f0b0a12140bd85568c6b36a41158dc687d7114432d932504f2162c36086bf09ce07642e5857701a6008400981ef255e099c8c383eb0dae1af4473890d0bc237646fd8487090a34048d88e0e87d70fec27c84ef09ce13d441188e300ea20cc1f584bb121e18d42538dfb1ba210dc32246359bc23efc21b8cc687d70da43578c7b10ae026465e86c3198509e620d83eb0caa4c9402386c10d7a31446cb8c690b161b041b686bf06c607646448c9f18aa172c2bb8d411ae631b4634835b078e18d413c43eb883632146388583242a31c48d88c5918fa1abc6368c91094e0faa228c44f09f2139c9928d6508ad113e27c84e708a2011c227533589f2139c2d4931508a94cce7288d7f043236ea998c5d50c4e17aa997d3251b214cb6632821718d116c60ec858b0b6143b6329861c9ca31b0435f83dd1ca10ff625383fc98f3190c3188da485431b0431286430c7a31e41508c8484db1b047df8cc704da43b22d8c6c10d7e0f742d853258cb24c92995c21b1b054ca621b83e8a64b1b0499253278d8218943138c85264b09a487644d1830613426efc6c10d7e07641ed85970aed16062c0848508620f922bdc57d0af6377a991c46b235d44ee02b913aa6433454691531fa45604d24cec5e30bd2267298ec38d03694c6e1c582c907994c662fb8662a0eb1af483a5317877e48aa3efc3b30da11e9629983b1039d19f609d90b106721fb22abd1790952155c268867d0fbe1e9298ac26718b9433e0bd84a909a135961338d648f5f16ac8674777886e00d43bb87aea6271b94988c6d717fd4b8671c8fdf9eba3dc41078e3c9fab3f7c7ea84851fad39ee28a9204977b4b845de4e719ce2121473d4cfb871a33ea987cb3f0bd23082986cf7b079e0e2c1664e798796470c1d986ac9ccf14bc8fb4e59a61a396473c820d1ccd4c36986822504323f32986cfdb041e3fda985c7fd13494c2628c8498a29312148a45291802e4a42983c38b076642b41e482c30c3d) (ReplayFast.packedGroup 6 0x4341178e091c1a18dc027410d88b6199435e8d9d1b4a36a463c804e819b0fec22d8001007e377c2d98422807f00046ef8597021a00fc63482a10c6e32042d68c88807f043406686430c6e09f4000803f1bbd033608680011bbe03342d686331b4904368cf80011bbe04343228216807f16b401f421786da0d8c6348c65190216b414e8c8904f617245bd410d8b86033499640d398d232047288216809b0f940698251009a3204634821704a2034c0268c810c7600042ef83e508b6377c2cb83db0d821afc35e90cb0b7a19846448c91009f1b2461f404d8002013c62e85df06da0d6c1f2827304a2116c02686670b49013e0008c5d0bbe0db41ad83e504e6094422d8363009e1984026829f16f6269c1558d2a809b00048c0804d07b60da427a81d900ba020c86c807d021a052c6d580f884a300041f280d31bbe166c2e185b10b5a16cc128841918ea31a46448c650baa09ec889805a87cb034c22d80011bbe165c36086bf03b24c5499a83e5083216b46288c89086a18ac23443e587ca00048c0845b266a46bc026835b06d2108c97391391a5e351c10d8d2687cb000422d9335235e46042cb83db0d8213e41b784ef09ce0764861909884fb369410a8d8684a319043158d9d0b5a3692069c00108b6034c6ef859703b2172c03893330845034e2e1800101a64c5406640d389de00041ed81d90b2e139c36084f906de01c422d85c30846430c2ef918108aa42648d740cd80e23972027c63b0c563822000c0cd08b6000403886230b62109201fc2151afd000e31885c48003033422d844f00021b0435f81d90006162c2d88dcb007e013c6f4843108d1013e066845b089e174c027403f8002000c2d8803f1b2a033422d844f0c4a19040278de8807f000c00085b118ea46f41248dcb0b16033422d844f0d821af40ec8857199a37a465785830862133c3b9874f007e189431585b8807f1b0435f91211bda16b432888e30aed000e311800301a600fa10bc21718c9034e0698d4b07ba033422d844f0d821afc0ec859110ae39442bb85b71b4a085c6c340d3819a116c22781d901a637642c888571ca211446c840d38b3a0334318857d0b8a1f1c83c87fb08b6113c0ec8d4b008e164442b8e5108cd00fe00183dd019a116c22786c106da1afc1b181d91c0e3754023859110ae32e472885771b3a10cc6bf85b701c2382414e827b12d9000e0018d471a6a00fc03181d91ca216543b885bf0d6e420201fc0cd086218ec2bc8d270b42086c8bb83e51b6e12143ea400380060f7406686c10d7e07646408c8918e216dc2bb8595191a00fc8b687c720f2160463e403f99021684632806f0fc23972001c0cd00063204638859d007e31a40698c510cf21fea069c0cd18e233342ca8c8d0c6a31f201fc00305463972001c0cd0c56181c2ef83dd08b6113c1ad84e703b200fc03183eb0af2000c151866104a210c43bb80d30802163c65a85950c6a330a069c2a30c0e0db41b1829f0dd62dc413e80d284a30a8c031862b0c0e0f741b6835b06c6139c1288401053e1bac228c2171af1100604190dd00fa009c087902684a30a8c2ef836d06b609cc655843504a22cba001cd35019a116c227862d0b2a11441f5859d080203340018635086215e401f862b08b6113c1b487cd20f244843fd8249198607ac2f58c7b016d18d631a858080070334218859d0af2380400183e50cf341e4200400387a616742bc85d506ce1f1c83c8679000642ea228c62b0c0e177c22d84e709ea36443308da7086211446cc462d87d600fc066862b0c0e177c22d844f03de163c1338d910cc210c460d458f807e07bc1248579019a163c655843506ce1f24998458f807e07bc124859d0af2033421893310f9a10063e3916c87d700fc066862b0baa177c6ea858308620fac6ce858f03de333412484011971163e2ca8e0b019a3754218862b0c0e177c22d844f09ce13d46fc8499090a197461043eb9baa181c066845b089e139c27a82a30cc237e41f585951c16114624c848518410fae066845b089e0a8c303836303b239446598d7f20c209ec5b840cd800234f42c780cd08a20fac6f344518b62106c63a40cd8b1e34f4000862d1bce172c0008db1019a076435f86c10b1615dc0008dcb045608646ca8d7b08a2447c6668ce1195e10dc068880e8c5b16c46a3858f8b1e34f431687948fb3017c8c247958b86000469c841119121e5472e462d8c5a00041188db08c5b163c69e862d0f2a08c46e047958d821af42db90ec8c5b01c4316458f9a7a170c3ca858f1cb91f566d68db71b860ccc8d88cf88b1f34f406686270b3a1e542c782311a5d163e06685790b1e31c406685790bbe41e42678c51199a165490a4795819a00042088dcb1bca0d9c3e39079066633f48d886c31bdd18d683c86348c5b170c72e4623800234e2066c001019a37a49928d950c46379c1168db08c474c946ca8047195e164436086bf03b2106c63a80dd042a35ec2d988150aed16e66cb8dec819b07642d880cd1c0e16449928e511b3a35fc10a83eb88223202066c3eb03b215ec7288591082203322bdcd2b042e349a200cdb5099d00062bd86c10d7a000420085ad0c591696360836d06c61af430e86210b720a6a233cca5042e3282069cce919ae085c66940018002353a027c6c125a50006000844f009e034c200c00107f6))) (q (q (ReplayFast.packedGroup 6 0x18d230ec865112e02f440a43c39f120f0c7cb41f183e21b6430e467d9a3e4c0233cc2b503c63aa2330c6d91071187630e810d11fd192e36c86e711a1191621984311d4111a62348fac8c830b0c8984635800209c2319c6e3121118b670981c68c3b15bc2b485a10c39113e161844e8c5715bc2b083db24f217f422945a183ae059447944d98a0a1682259c4d90965059637181648bf70f3c79d930c8b4f0504903416591f2043608681650b4e009400d81670bf62192311d1250a8117ee41688ed09963fa22f5d0d3020a473a273c3bd09cd16fe1df92568b730e2489845b1a07233122d3c0250036008429c8649077e4bac95b45a5820e19f22d0c5410f460d622c7c72b0a81160e0cf851d20a116061dc869d256a0f1a2bdc3a723e5155e2ab88d685e30cfc0f182d505e1155e22f88148aa30e9c9714525a07237c2262cf270791123e3438cbe87c30e6c1e243dda54a47ec2474165a4ae0efc1ee802500360f8435585350d36059426244f9a21a4a92273c617053d0f961c49208829f0efc0a7427d85b60ee4325424f877e348a117c2db075a0caa086c4e7118a04340f8c1d711e5043608683b307960e2c442822f021a0ecc90c83cb07161b8c13e83cf0ac2004c17381f103c63d9429f8f6307ca208c12784ef8ca602e21f2c09724f23a4213ec3b324322142127c24f1046200c40d85d30d721a3434e8c0f1015043613e86d903ae21641f283cf0ba649fc164810d104e19dc44988e7012e3f6213ec22f0ac20b9c2b983e107b637dc34581d724fe0f92117c4e7118a139c0eb822f0db21b8c27c83db07ba174c20e845b084201c4086927f09de15ec2c092171ef6154413e85250aad16061c68389108915ee40092cf104d155e41d92cf10e9149605e85248aa3210c967889e8a4b0e9c91d85d689df14947bd84ef0f6e1c4c40a8cef11ad13be13e850309de150440488270d0e093c6c0452587122292277c50304fa1504452827d0712485c343852510ea227c27782ab23d5149613e9131049e0b2429284c711d9149643488db1132322c44344f9919a22bc923891c89cf075c27382e70dce08ba273c1d70ade15a42b0857307b60f842738df70dce1b94345927f1225139e0eb856f0ad215841ee857307b61b9c37288551226174c210841d021a2084038845b11c233bc15e8099240509f629085250a4e148c13e44678772451210bc45b143d075e10b85d303ad085e2a584471cf623e4223846703ae15bc2b0802500260f6c01085fb0166106c2738d49042e144c27c88191f663e7c3728487101a3c7c1d9931e89f3006c0108ea11c8e034406e8eef1f12031c79d80c889cf23e42f088d688cf067c28b8216888f23e436b88fe83af111c82288f903ae1b9440641d7888e41141ee83db083a11ac47c8467033e145c10b81d688cf15bc2b085fb0026008405986e5117e119c4244447a08a23e426784e70a2e152c22388150026008405986d710a213e423388e689f3152c27384470a26145c267853b0ade15a4012801307b60ecc983931f08d23c7c7cb8f9f1f763ecc0c1912289eb1a2c35d44e789ce2052277c875017a227a273c547099e14c429784e70ad215cc35d86b90cee39e41c688f90dae239c94f885889cf15a42b98469071639e435c44cf88d6152a234c46911c617a444744698bc2178c44044678132178475044558a5e12f2228c3b12365111e2b78561088e17ea227c3af218d111629984438a2e151a204c3bb029d1006270902687d70e2c90543e58ade15a42b0857307ca244c36b891887cb1b64371891c86d31b8c47c424f8a6a093a0ebc8f911fe1b7c46241d583aa075c37742a1858a464a14ec389242d093e1ee83e1049d09b6290826c84fb0f741f0886d049e21d213dc09923a109b61ee83e10a461494476824f11fd094607d86ec845f208417d88aa842f1af42989050821b11b469940d3871a485a066c38d124d01567a1853f1e81013e775853f1dd100fe01f8f3f09563ea201fc4a9094e3d2a000c03f1a7a01540009181009e110c34391ae80ab03340698055000246040278c5d0492165c1ed86c106da1afc1ad8687235e10b422282730aae08c410d857918ca432c644932706ce1f2489040d3800210546a340558002033402a84151b75033620b800080ab000402a84091b61015602791b1000233e463680cd0302165c1ed86c10d7e01540698dc7222a169c3c184830f9646bc10e84431aea155c86583671b81034e0008ddf0b7a08746ba40cd800236dc20b841518fa08c46fc404f8002105435d403f800200fc02785c32302013634386ba807f13bc0008597007e103427a8ddf019a16f425d8c5d009e170c22d91af266a1b041ed86bf21961f7463c8c37009a37b470a84a71bfd013602780010b2e00fc206845b235e4cd46ef80cd0b7a1b041ed86bf219613bc27a84bb18f231742e187dd186e034c35e8c3f085a01348c0810d04ee07fc5ed868f04da03842a8410d9a062dec15491cd17f9034e6ca8da9094e3662066c00108b646bc99a857b009f00fc00084191a8d00fe02780010b2e0764066803f18ea16c4069403f807e0336027804d0002165c0ec85a91bd236f42d88e512656381a027c04d0002377c06685a9190a36f42ab82191c0e16cc6c1403f88b61b0400083db0d7e165c01f90cb1bbe16f42d986bd0cca) (ReplayFast.packedGroup 6 0x40ec9634883a13e1a7430786130cfe1ad21eec51907b91f2626387c88603143c180444b8002112a440c3891ef521fe2bc933090f7149c6454875800246aa436c001234121a6000918290cb00f43ec401d801e0072430c3ad0f4d0db61af836c90b300048c7428b8b160a2a31ac35b0c6917c62f88cea861b0e84186431587420c520e8d09103a1215e1d08dea820300dc08048559a2a4462367c3b50d9d21461ba926c90970e1c920463d870a328a1b6c36d0c791b4629a86a50da1077e1d9925683bb07740ef86bd07660dc2424c89b0dae2272423c39d25aa3312422c847012e21ea41dc37f091113de41d84f69087209c05e8e12907f040c40541fb82060d148aa400983ea07ec004483da472150a41dc097013221fa41cc53124a520b629390b0904f149c6f843dd88da33fa09ac47507b9008e2f48b7e8033008c0ed80110032076403e92e08047008c82281348047152c2b185750a26008c345819908361aea09ad20511f61b5c47a40238022008c2898517026903260649164903b1a3c54740c98032007c32480c890330b54960474f8a26150a27bc83d0136212a105c5352209031e43080bd112902d6441881903b600440ef81d9003e0ad441180b1016a067c28e820b018e0eb41c6915f065641643ec8e391a5d082e40e820a818f004400f80b503b600640ef81d905960b441da90e70e9e3d7471c87b309ee055423680c708c91d3e1688011003e02c40ed81e30e9e083411385d31eed1d3e0ed801103ba00640ec801f1a5e3e543a791a31f22152c7c9853f114d208e0ed81d91d223a4c1068e969043149c2968c3c903738cc0be8e429033206c40c81db002200640ef81d91fbe13dc03e420b83b607647ae8f7104163dfa40dc1db002200640ef81d91c7201f427b801903b2076c71c808d003e206c00c81d903b638e400f820d044e3ddc20d8f7301aa031c770481d83b6076497e8f6e90373d6410d8f6708363d8c0639034903302340ed801903b2007c7ca8fdf0836031c74d40a985aa4b22050c3b5047a0a7c0cf839306e20b8417180a1014602a401348158c9e4592407c09b013228f2406c99d12ba17844b240b3853e442c3274015802a002c059480b83121bb2404d1d70d151f9e284875a8f2b0eec3f3424f8a72093a354c6990c3638b2009c38d0a2e471400990268c3b40fc8f2861c803b007400b87948d4b1aa4352855680271e940098c6285d30ba49424803812e4a1c93140a1847a0a6c82b80a104dd127629887de893312746418498900314d436647ed8fda07123fdc51723b1142e28b920487bb142c08583dc885304f421447e58a6218823f1c747050d1f763fe881c8fa301ec03c802681071a8c0aa84c08027020c0218012837740fc1a981ba8bfb159416d85670ab617f2336c69d0fa1124e33684930d1503667d78ef301b239323eac0e5205206ba3e4c4750a4612c23e0c7e323ad1ef62938fc50a81004e0099040819b004c066479580263fb23bbc0131a511d3e0098d8a8e57004c6d1467f802619fa0abc01302ad052e009814a8dbf004c96d46cf80263d3235bc01319e1198600992a883a3004c0e8464f802636ba326c01320e9192e0098d7c8c7b004c6b644078026101a319c0132129187600989268987004c261441f8026107a308c0130fc9180e009864e8bdf004c2f745fd80261f022c8c0130c21160e0098ca68aef004c62d415f8026057a090c013024115ce009926e8adf004c84345618026435a2abc0130aed009e0098026898b0e2426245298a6a1a6c366444b8092460a223cf5f065e33b21b4c369107e2c0a1b4c5e90bc62e9a0d2cc3916ee182c61b402980260ed411e82db0f7a068c0d28029252e009c8fc92b086030e1c04e921e84f30d941ab830084db020463f425983c609620ebc9fb03ad02860098591089500ae009802b0141091e00790fc840308041238ec708623b0a123c435086e406a100d0211d9210cc80e41d79806302426489fc82cb2d0426689d28027004c0eb88f302ca192a0f8c5310d99004e0098446826f0eb48d2410d80e2175a012c3b12635004e8fa81d711e60da40eb88f3021a155c1008661002609e422d85030db22164449925f0043025c294401b8706434a009c279002611b400981d711e604340f8856f0ac2180c2ab92a30ba609b409b86d90bf9004e91e864d03ae08042b9863d0b0614741c6856f004a006c0098021048e032441690270266187429b915d0cd605aa30ec021003603244798633099a1874775464d83ae11cc13c45738ae6146c1c680211abd18ae1d585ae8bfb239c43a88931916227a2b9c38d08d211b413c45698ba61ae2100c573002615840f78279040202ec93085690036081c2ff4201802615840f78573040217f43158291079d18ae009856103de09e42ffc5ff1eba3d6410d8e3908363d9a2ffc5ff1f2a106c7ef45ff841a089c71c841b1eed17f62b4801b24c23b7c772820724e90806012801b0026008410080c90b433b8476f820d1dc915ce009856103de09e42b78569004a006c2b98021088e0f3c163865b04023be46b78447079e0b1c30e44478b42111a234d23f079d0f7e0ce83ab0c990f6e1d986ce84f309e42b7856107be11a41ed862b0bfa287a2abc6d9104d11a62b7856104f217fc23481d70aae23ca31ec6bd03ae18f4479463586da)) (q (ReplayFast.packedGroup 6 0x15ac77c80c703b607642d04011808e204400c8039059202d41d881a1058e076c008801f254602c4411884509ee21040fa8d2720b20e247b8833708da152c453404780724a8c408803900320b1c16483b10022007c05886d9016a06844118841108a07d4023838903b63dc419b80c91161011e0ed81dd20b222740fa8d2680732304373803911dd00fe29988391a4500e6822801991ea006437288c0803300e41c486e300321f7201cc8110ae215ac2b181db0aea1b5c1e583ad07660ec41d788b910e2212477c8c4c806f14cc3c2403398ba012424f4031a3fe490c366402d864e0c8c1b840058802073a001c0051f7a000c02b8f8a8007000c0028fbd005a3df410e859d1c9900b60028fbd1f360d9c3064005800a3df401686311ed900b67dc802d1c9a104c7d480051efa000c7d08f9b0062129426087af0f02425c01988651e4100ce24384d0806300b4726841b00623c847cd81831f5e00147be803304263e2a019c0031f42121c01b802d1c9a359465686450a7e1352018cf9b000a3df40168e4d08263ea42d591bd05160e3c0018fa11aa646c47e1848510663d2c1888c6f040a19aa016cf9b00de00160028e4d005a016c7b6402d805a00147268d5100623e2c06e80d71d4e3bcc022806710d100c601680051c9a447c6b28ef301a23a9a016c0330062001472680031f4200b479080370072447c779805100ee1c0c84b840f1f723ea424390cf233a3d2c8978fc080733e2c00282151c9900ce0028f9b1c9a036c0168f2100063e840028e4d1f5e00cc7cd82251eda00c401b911f1aca3bcc7538051010210cc03b870120f21c1c1f4809f0aaa0402019cfaf1c9a038c06c911f1f1500c60028e4d005a3c840bf8f9a800b000c7d0802d1e4200dc6a8885900c23db484e827700623a9c0028ef308363ebc06a80331f16455c7e0841304da3ea2019cef31d4e3ebc0018fa10866093465d87090ee600ca002c0311d4e354442c8f6d223e1dd47c58fc1000a106c7d74005849a000c7d080e10c6e001401f403180063e846a888591eda161c030909d0b66440c1da830b005a3c8401d8031223e1dd414b84c3082601f47d481471f723d2c02c8038806300c4779403f88263ea201cc03f01d900c60018fa11aa221647b68587005a3c847cd84131f523ee4639876f043e43047c590db22ae3f02016c02d006239342098fb910ca00fa018c04b1f5e000c7d08d5100e200c401c8f4b00a6016c7b6844b23623e6c0338fc302f203642c280770e0241e41f4843108663efc0238ea680733e6c2d980391b71012e01685b3083639342078fb9007e012c6dc402d805a39347cd805d1f5200e4375405d805a39347cd85b307f601746dc8f4b02f2065c2608a0c80bb00b4726804b9f3600e66a88d53044a08ac7b68f8b00924634957828f05f2412a016c86500c2427413b85b322060ed46a888591eda3ee401e8f9b03b63d2c197817d05c2009c03f841b08263ebc7d48059005a3bcc88f821f1f1500b60018fa107fe1df43bf878120f21c2c84b8039017e117c269400380ba393400184191f79000e02e8e4d082e3ebc0f78fa900963db401687830f96088c7c5857f0b3e08847be915700063f02110c04b20a900b602e8e4d1f7207bc7d4859f112a00b2025c02d009646c47e1404b83de3ea42cf805d1c9a3ee40258f4b0cd21e0c3e584171f5e45c48b686431f7e16a47c5404b80ba3934016804b0fb107be02e840d1c990176016805d1f7a016c7b68f9b1aa2012c0f78f4b10da01ba0f7c02d00ba3ef47dc805b1eda3e6c0c280711aa204e40cb82191efa112c033822101b708ac7c5405b844a3e6a016c05b1c9a00b47de805d84623e6a02dc05b1eda00b47de82271f35016e02d840d1f51016e02d8f8b195a3efc2cb8ccd1d4e017402081ef049200b47de84171f5e3e6c31d859f0af217143e387c50f9a4304890913b1f823bcc3ba821b1ef9017621a84171f5d016e0168fbd00af08b47cd402d8d2200b420a8fae805b0174779805700b63e2c79080db005908561158f9a805b0fec6a884191c9a3ee4016821503023df403b86ff21820ffc01f806b10ea3e6c10f8f6c8c6308347cd406f84323df202dc05b0832393202dcfb900ba3c84016818100de1054779807101b21a4402880770dfe430402d919d1efa44247e0406f9e423ee40c0802d00ba3bcc028807100de3d2c036806b1f523df420a80d90ef6016a037cf211f720604016805d00e204e40c88fb904423db4037820f1ef901be779805100e201bc20a8fa9007e036489542219f723bcc6b28ea701a2102c260803f125d0176110805d00ce39343188f7c844335441108f6d10ea3df420c8e4d0c6308647cd42218c623df488f8f8b08320884726469188163ea2318c2111f7a10641078e4c8c1b08c472643679f36089c7b68cad1f7e455c7e0859d082e4c5462e83671f5e3a9c12487c7086a1f3443f459d9f723e842ce8fa90b3e18347be91571f823e6c1138f6d195a3efc1b387c70f8a41e486083330cd23c844328f4a8b3b10447d7859d1efa183610d8f9a8b3b15f48ab86eb1f8209dc318859d0d22171475387c50fa618342ea8fbf1f36011c1138f6c912b21943348f4a91271a5c171832e835313b427590b3035207a2447c5d1254d2226237854a910f0b1482b416b801e002c0b548858a32) (ReplayFast.packedGroup 6 0x49e09380390db206ec187867705f2140c1e983d72116317c3f4808d06221fd43c6843f087617a422f81cc86231b9c635887c861f06ec216850307b20f5c17c908b18be04743f48df3093e023437388c9080e233c29187870dc61d7446583f1033a031c42e42f992164b3c23c41278db21b9c093830f24fe1b8c48d412780721b6424186e7024e0be4281830f119e315c439819310ee149c09c88bb07460712187d2cf11850be633b81bb085a140c1e983d907ae03ec20184911a621e5c29e875c837706ec373812705f2053c187852703be2172187c14f0a6a140c1e983d907ae077c46388bd10ba1474848819d11421d7434d867b0f2e124407d92f7204d0be609388e5119e088e28e92df20e6457c052810f040b057c9278026824f049c9678911098e242a0ddcc5f0dce22f437181bb119507368458804837711b410241279192131c46340858a6e332423b851b033e049c81e9027093606dc341835306b60fcc24981cf010a019a093c53708ee045c09381bb190e019c0138405044506ee29b84770a36067c0e6903f0376019c1b19136807300e4136c6d907fd00e601c88fd05f2093637383fe82b30b248b9411588fe056408a915a8373077c46140cd8c2614a201cc84f019a06e401c844b07fd00e613d88f1049a4c7462f84c304da204c26188d50a464c7404683d307b20f541eb845f08761e1c3c5879f0eba1e6c3e4819d091604e433b867b00720c3c42d426d8a4602341e983d907aa0f5c40b88d908be10ec3c3879f0eba12c40ce81390871093626183d307b20f5c08e811b0622104c126808d07fe148c13688d908be10ec3c3875d033a4a8c433426d87fe148c136431187fe047408d80fb0986148c188836708f31b9c463436787a60f641ea848d0f2e1e7c257868d0dce1b6442e8553119d093608e80fb04f6104c1b388df11b2148c126819d2546217a209c27b103e4b3c2094367871a046c08e80fb098609ec1e983d908f2241c454848d0cf61e6c3f987fd18d64a1444585df06cd11e626183d907ae148c22f92a308f2067431144798db211e2261c27b0a06143446f4479a59e21ca203c3d307ae21f420388bc862306743738310837303341ff852308f206e40ce83d707b2140c3ad87b718be1b9c2a086e308b6081446541b988f2317c1ff81130dce2172089c11d03724b7c089447991d20ffc291909104db228c69f826c8623231c13688a082271fa41aa80a502260384013835320ca072a15cc3bb0192072a145c2b9008d09b61e983d907ae142433d826c849b0f4c1ec83d709fe0a2a066c82b109e0ffc188824d019a112e37388c2887300e443340cd827204f406644258f72107e38e818c819b0f5443183b10396441c20f80cd00d23e8a20fc6d91215104e36c882486230ffc29185031a7e0c42203c5e9087d100629c812087fb08dc10a4121871a0ec4090424d87fe1b641264039876200e48af424d849a213c13d83d70a12100448b88730a461b8c373891b119e0e341d88881263622cc44892ef03c6041c33d8d2107f91006431850907a60f641ea85530d1a0ffc37186e7095e1e843cc848d01f6041c200864911860efc29c8de326391006465888111590ffe13d88f087d304e4883431d83ea0c721b3c2c922fe4c6a188c3d907aa0c42147c51513c500fe1df91071a2a00fa145d19b091909ee409828b0a9611ac22d828f11aa09ec222884e864f1c4c6e243238bbe1972145c28b10c50a3e14788128623084c3d084b086171c4c677428f851e152a01bc515006d0a3e238846b08b60a2c1e983d71186235447b88630a1a17840098439109e1e3c04c8729097d09ee1e983d720da143c13d428b8a96116c235847106160a3c47e88d50db60a2a185c54b08d623542a5847108b60f4c1eb850d11ee204c2f084390f1e1ca4677850b109d0936295819d07b20f5c26487e7049907160ce83d907ae137c39a81c4849b1e8412642f99186077c475428b833a0f4c1ec83d70a1a1d743c384390876178404688cb23920a2a14bc51521190a3e29688fc80bb10ac02e428b85161444286884c851706741ec83d709be1ca446a881319de213a136d1e10ebd09361ec83d5027a12c2115c45b0a95088e29b91f6831b01d41a2818c84430e24866421f96f602f45704045847a0d541708271110e01140134215874207d4155828284270f5c1ec875a840b0fb428c811d1bee01448ac847b08f2016c052815f0b9210920f7c5d308da1092021c0430d9604ba0eec09b046e0a9c3a0863c83b7076c73a820f1fad076e10682191ca9076602492ae83a33e9c2538fb480230044368417f8022220a0afc0110fa1055e00886a481430044050414b802220520a3c0110bf90486008861c802700440094029802200a2066c01101990406008872a81db004433f40e38022055a070c0110295037600886de81b7004436740d980221ada06bc0110cc1035600881d08193004432740c78022101a05fc0110c6502d6008841e813f00443084081802217ba03fc0110b2101de008858280df00442bb40678022057a02ec0110241016e008857280b300442b740578022180a029c0110aad009e008802680a30f7427981e8807313840e7401180220f3c01c404b82ee060c7a7404786ea211a00fc1e322f900661a089f08023204400c8039002215d42b18571058e))))) (q (q (q (ReplayFast.packedGroup 6 0x64a19ec3d9189109ee2f085e3165500fe386870f0da61c4c1a48488801328340048021007e1b6c61c86e5107230da07fc6bf213500fe0108009007e09ea01cc03901fd0a2601c8558835300e4379403f83521b6c01f8c3883530dec36d8b771872268c33682af03522b7414490390ec60f1419e8bd6807f19b401f427b882600220d4c39d07362a9a004c0091419034e04c843a8013034c5fc836707d2002207ec6670bbe027c13d4009801200841b389a314f611bc01b83871cf610143c88add08fe03f43968713196e21e40d48b3a864f0c9c396440585920f5a1b3c021001239ec11cc491186d03f64038c388013305c004802114f608e414e89a319de026438f872501fa40e439f8add06ce2ccc20282b50c090d9e41c820b1872429c5eb4239982e268c67780990e3e1c9481c873f01fa11e456e8367041608e41508b8b08fe201a105c38b04150d9e1b38be717160e8c66f4479934614c42268add051311fc5bb8bd7074e336211ccafb1a5a2d1a07ec5330762220498d91d7016e04c42578e848013002453d802101fa305c4d18cef01321c7c81c823905122bb4625926720ba180405b8b450bd2112e760817d1d910a264d180990bc241743009288847333bc392878d0e3e40e404c85110a62113461b84df09ba2b748588bd681fb00844d1853318c61e9444091d720ba12c404c8097165500264d18a7b0042130c00484b50132112c23c86d706162e22004c039134614c4856844d0c0e134461288dd16da2b545e782b1074e02f409d81c10e5a1cc43898745196e12fc3768287051208e4047809301fa0022268c531089a268c2888cef01321c7c39290390f1a2b7426884dd186e137e2f091f089a337c48588b568987268c53d80210a660ec463187a51102475c2588099096a113499044b1826212c430080b71d423a14081836889630e2c8e1816b0f62437425844b5984a1b5c61344b180ea3862185cd2d0dae1cb41858c24895f040c0828bb08927142433d928485430a9c11b863c81670eec0d085f7071e08f41628c930542349431a80ad00fe068c059448b874604ec0829250887340ac25f40d3934610e45fc838d0916034c0658add08fe470c0b491751da9122e010923d0915124636b8c388917142c4d1844b019618840d28ef108ff02f45bb44799896309c2308c4b1716309c158850d0bc210ea225caef0dae2bb221fc41d0b76342221dc0bd01ce1c3438790390f1247a46f844398042004c5fc41ef87da07ba010c0211869104e3728c36803b097c1c882db2412057400e810108030324907402180420ff21eac3bf0a724794883925325da348a18cc2d50631008661a83d5004210043248362880f117c60b42f1996e33bc595402187aa10049518a0d00421b8c29c87df0d1a42e45c48be51102101c5dc871f05aa0ce43a88318804314e43ef86991346031c2e6802108b6117c60b83ef1a1100864d183b12172182405c80210a0629ec209838b05e1104e281920b05e32ea45eb82f1166500861ff90330ca610e4209802115f5104e2098bd68873291452d8413867e3fc2203cbb906b22a2a202c1e317510c8e303832288031b6461c4021804232da1ffc2c920650f5661a83d507fb1b9c5fc43f38db21b9c60643d5986a0f541b183e9858e0f3a1eac3d506c50f9636c83d887ab28341ea83eb13460f9456e8b3316ee0e3489882a3104e02f41d382370e621c443a282890c0e42a427087cf011a4a4a1f2c3eb13462b745998b77104e1cb4389926314f50f5650689a307ca0fa41ea82a305921b645c58b47104e02f443d80750e62309c3888c9720e50f564d183e507d21b641ea43e9879e0b241f283e91382276450c89cf245e32da1f4c3cf05920f9415186d917162a345a380bd00ea3c921f2c6d915dd0f663718c4a87af17dc85743d5871a268c1eb89d9143202f41d983c7019627cc89683d487af2ddc1c683c702d20f1c4d180bd01962f5c09d82ab1dad0f561558c6687a702f41d380750556175a1b3cd2d214e2d5a1b1c6e3186d0d6e3718aec867748dc676806b22b904de09b929510c10c461dd8795039e0514064430f8102011217cc1f506760aa47f3427ba5661b12136d0b5216109362e6865c83d308f41de8617058a112483082530ce616f40408886806707ac8da8032822f045c0f4421385863f8a105c2c9078d01a62dd806883771a1c6fe41b98b9e199a0abc68707c900e601c826d11f900e61ff86e3049a0ffc01c85230a4e06ec42e81df10d500e6105824d02ae06e401c819b07fe14141eb83d909be1cd44758cc510c5055e0dd803903360ffc28282130f42154c34683d907aa055a034d081097201a418f420b916a35dc47b41d381da1acc2e690d100a50736343927e838b1a7c34a805282af0fa425a4127817a0ff2033c53700ce074a01cc27b007223c2055c5d30d72037485740398072213a008c157002220041de85b70c3d021605280ab004d00e601c86d9024e02140e281cd099a132c48581df1201073641b882f03be131c41841c5810a07143738828838b133423c40858a061b9c29e81cd1052233c26588c9010a07120e6c38d238620ac1ec83d70996073417c81df10d6082c45b42f987b20f5c43988bb041706748a990b0839b10040428910838b082c09c85031186218c1ce8527038906ee1df925711d5) (q (ReplayFast.packedGroup 6 0x2f45be41c581da1ac20a1c19908061082099c5ef0196004416481df0c420e2c11285f10b06050c8e1907d25c2106c0998d6e828709a413385890b1615842078415038a11f40a184e108ad162635c85890d75160e00882c90bde032c2c185bd009d08962f780cb00220b2429d84730ad6160a0edc1db044a1674301820d1cc2121473446039cb612147294225844a08647e78fc9090a3f1a0edcfd50c06076c1078e708c073fe47f984851fdd17f67ca85fd0436453a2fecf67041a3dda2f7c011076241ea2ecc1f50fc505b60b68e2f1c7a060c72145cf9cda4bfc0c281831c6116f6231821e8b6f1b64556458f8a4e163c41344f58fe213d22d9c6d9170916ae36c89f48b531b644ed459f9e5e40040ba8f508b3b076c73145898b2a07122c1c4511dd204ce371821e818b48040628132866307f40b183308aff42c45aa45598dce263a27cd06325090bd616a810305e910ee36c8bf480230044212c6e706c31b645ff4353820e13342128540802315cc008411181da160a008c0110dce1b8c4ca40118022029e37385a88023044429a92590d36495c1a9835f06c2029c23b85190ab212ec21d8010814f1a6c2df8111015e4964373857f09f2029c371859c89f31b8c602859f174213e4535443b8d061ac42c4858b059e09c2088c43b0ad614ec23985a90b7e4964088443b8dc21ba461f86e90a7611cc2b585bf24b2087c21d45a98db21b8c60945a188ee45ba2cfcb67104e2b3a2cecc05099a27fa2c8c4891781161e6778a628aff032c1378eea8223032c1378ee8814f053c08890530196029a2aac46317f909be2bf8ac883cb171c029411f85b61a8c1da8555234a0c1494790b6815b1a142e686ba814f0e3c05381e5015a047c13c826e8b0b43fc85b4241848241fa2abc6890aad160e34d85d30d610b0616082af16f515fe05e8b60832b451c0ca45798d161ac2195c3351031029e19580a7004d15de2bb8eea805f00bc49e892d020625fa2bbc0d11d3915d64d3845d133115ce34d856885030a047ba4571817a2dd22b7c52715a510ae271919486570cac0134059885601622b5c46308be306a2b1c001227d09be167826e8ac3172c2e880528ab317642f8455787ea4c22195c5611ac50b86170832a8aab05548cb44df82a6137a29ec45f183913fe22f8bec89ef1b6456844f38c2e363a26fc149004d134636c89ca89871b64257c6e315e912562b0837089231b6437189b288ff1b643718a1c88f71b9c36c89968877032c7744413816a184c1ed43fd904e02f494543dd807a195202ec07f0cc5014648283dd00a246a402e43df816a38b21ecc69301b1045e23d8116867b026c2f2825a81ef19c407b8480864f01d41a2818a8617223c05a41a5861648ec0d241e9847a1af41de81e906e10c2e0d289a3057a2fe2132c3bb047a0e4c08c8005057203240708e21207d00160a2810f000908e61bf81ae834b0c9c0d283e904ca133c11c42898abe447213dc01521b108e619381a50472069c4d1905d016e12bc30082891d410696132827b111209ec1938265061614544d1854b079e481424a80cb08fe0694778430b84ca0a3c13dc239034e099400483271346152c1e7827b0592194c32d80b7095e42b435d86b90fe20c2c065847f1d010c2e29991ed11021ab42ad880884f70c9c132854b08b608e44d1930d04f60c2c36b833c86172e24576830b18950cf62888b8b184e2bbc2f080d284f74c341e781a713460ecc29890ad248e0f2c8eb8c53071602dc2578601067a3a0475080bd04f62e2219ecad515ca2acc2838a988473099419e904504710c9e1329045064d0cf62858a7a864f104c5fc431588c210ea132c3150782099218ac3fd18690bc61fa808d110904661c9811885cb1244172428984f630da132c26517f20fa41ec41a983520a22132c2f104ca2fe44d1833d05f62e1c5db838109862bac05e8327168608dc1ef8a89196e1c7c81c83151be234b45f18521089a31221efc2fb176e0e3496791c318922f8c16a83de864f0e2c2fb82c9015e0f248988a8906be312413983271a59130e17d8bb7070200949518b43151208dc65b834f812e007a19ec00913460cf436c8405069e2ddc56e8b33080e209a1a7c34f148a4b3c5c5434f880a29ec1c692cf2432470c8488aef168e2f9c1cb8bbb033a209c1c28237069d0f962938adc86b7080c2b3855b0d16454219ec3b1079e1b6461c8539018e02e46f185f30ca60fbc229426597f24c34132833d07ca1b5c623426593460ecc96787fd04ca41ec1ad44b583ea0a1c42b86070d1a0f6a23fc47f15b90d6e1ad86e30a4e2e245a284b19be2101e886926284cb1b8c545426184c209941b842f180120f645fc89a3096212d42618407170e308c5448b4305e2359c1504407895e2b7423f8407108610e452244c393460e2c164913109862e1c6118a8915d631249178cee8987130c36c8c268987117c36c8aef151a2e2c04c80bd087112d662f838d259e48641e7835d0592450c25a8b8718462edc5a18c410cf64a3225ac6d915de2e2c613887b168d12c64d183b1004a22047bd92a306aa02dc72784af1d2e12c45db833717c512c625786d9187214e406380310b9a3a4c10d8e9e895f12bc04d8099147112be595809714e50f661ec8c368923159c2b684798c3e1b521ecc9a306cf1b8c3fe43498236) (ReplayFast.packedGroup 6 0x28f452985e908be04a2176c50109b61c4c3db854108be259c2e985e9217a19dc35d425d813a17a485e825d02060bb440542738cf64b62015c2c500550566088827302b20d82015c3b70726068411e802a82b314040ac820b076206941ff852309961b641b7812114be117c187818a86df132c1b7845f0d4a260c21dc13f06bd0dbe26585230a02150426c87b7070e338c4c14353827a0e8c22f87bc85e71ccc3ff92e484e7044429d86d904e600841b08393242e0444105930305e6132c28085410f6a40e41b78ae284e71b64981827306a50d7e19c883e84e71b64139836104160a7457184af150109ce36c83610a020e2c164820b15c62a045be84af027a0dbc1d383ff0e5a0d741af87130fde09ca1b7d0b11cbe16ba1a9d303181a2a34577820b17ce0e8c09d9251020604142e98bbb009a310a043c539077e021c8b2428781760a1a138cdc90afd03fe3718a7e808b28ac63b8ab6805700ac07f85f5010201fc88b402b858a08f41db8393033e221c1388635014600ac1b8829b01860112198c45f0a02323c197c3531681062e09f818a82b71ae4197832d0b8e36e2014c0bf06de00a2088c6e70222077426192590875049635183b5033e0e440a382db0476465c1988e0500a6056c06d87c3024a009c18182fd84860bf2261c53d03ba077c36c866a831701d419f818a89231b6450541dd83ba158c08881dd09e60bca0eec53b09861adc0ee83d18b7e0f4221ec43d191d07760ef86b70a7611cc0088601092207742f48fac8d6f1adc08884f30c851ade35b811109e6109235bc4c302221adc36c84f3058e45cc5408c0b0e4a1c4464789a88d6f044400884f30d1119ce15b81e31fa5130e33984c30c871b645094259856a0962261c11124b2190c27b8643098604443218011053a1a9c365845f0db21adc55c46cb8db2254a353c6d9153d190e08892590a761b2c1e886cb0d4e1b4408886d308be323c38887690c860e741a387048c3f1b9c30f46d38dc20d82368c0110d9f1b643738b248d9714f4353845f002207743658c8f0a4e1c3481c90b10d9b1b8c5ed46cb8022077422f86a3191e1c3c3f786b50cee31aa0eec53b0db20772362d10d24bd1ade2f481288d4f11ec248853d87d20442179c6d90a7902a61be80a905aa078c34692b305e51a9636c898c8d2b1b644b346918bd22a72339d259022119a61da90cc8cc324e404d8a308b9318542e4464389e62ffa27bc6e709ed187e36c8a6c8b4b149c2d24589a1622f6a26dcc7718162c32257cbdd175e04ec1d1861e836b117457041218db2250a088c11103be1b640908b7c8253026c15a8c8f0df60962090c5030222077c36c8c1d00221b64088853b024216242488129095e14dc0da81dc88a308dc2f4863083bb0d9c5a6412990f61b8c5a6412180221b6408881290a7a048426889d3126214dc0dac64303b9048608886d9025214f43308121036a1b6429e811103ba02ec2288ae2836b00440888943036a254a090c01112ce2a7c51e8537024222040b28b41161a041c33d84db0319198608886d9025214f43398011034e0cf425f87250e7e1a441508383046e066c4a9898d0bd20ec41d086690cc20a8c81989828d230044344c6d9167119ce008868909a2274c33989308d1300449328953153e0a8437d8c8e8ce740b40ee412980221b6409489d310f624c2094c6d9002214f429386730cfe0e9c3278689216204ec39687bd099a1a4409489ad10f60592348c01116720e9c0ce887b25e6260a344c98d10f62c6233fca3d10f6250a339c1a7067a12fc38f90391be226a2338c45d14fd19ae3718c2c8cd3302c04e92868cc30e142f48c0b013a1c7c39290bd0eb21cfc8ed430583be2b8a139c38724a212fc07d808d060a4ae413945a5899a169232dc19b0e4e497a32ac1e304a9193e3518568836b0e341d88537024249ac59e90df1102073c87081b48c8b026c4b8457f8afe275a140ceeb05023ed2104c209097517262e486648b13117c2c44643817649aa31eca9d181628aa31dc63b0132026c517463b9ad224d22bac099013628da19ec80f128602744b34225844a26a215dc2bb06790bd61bf82f48ac715ac2ba42fd85fa158a209c565082508861d6822087a3029c1e843678c4a0d9a31bc0110349051e1da81468c67144c3e046318706200a014c38f0051188e282854081ab067c06a41118dce044229ec53d1351187e08192508223044430ec4ff131d0446373811106c1183636c8c068223140c30689f71592495c1cb86ab178604ec3de84cd0a522fdc3718bfd019a183c08846118a4e2b2216ec2dd14a9183637385bf06c113760828b9c866b27bc19a89e0887b140438787110f121eec21e84dd0a81180e2f08b4c8bdf269c4b7860b135116f611d868500a500ae11e802a82671b644d44011826647d4008423fa46e08fa2c1c58317191676956907c8a6b14d43558030826704cc00881df092108fe0b08f79047d1256668849489b71c6c38e87990f72136c2a0458b8d4e4afa2c4c9b308ba267a227cf0b04323bfa187c71d0f721502171cf091cde034475b402b83fa0b8c015837081430b0c22781fd01410b8e17181ff061d160e91390be8ac305e47ab44bd89c6138425e423f82c24294033408b847e022a23ec041007a126a104c209097904ce008905d002204cc1e7422595c6))) (q (q (ReplayFast.packedGroup 6 0x3c74789817b1c5d15fe0f18a9a8adf41dc38b868a8acb2a6c0f18ab48ac705ac877453d80d6065a286d1ef0ec114065c781f517d5126623b849889b70cdc82f44d98e8e43aa142c5650c360f7a0fcc3b71c9d07de1bc8284835307dc0fc81a889870b6c92244af8d1a04e490344ada13e1a7406b86b488cf0364925445f870e19ec95287db062511760a089ee887b185c22486991ae510ee2858a12885f0af46e942f385e633121ffc39b0552374a004ca0f208a00221a9c3570486357a190c2d510390c5636d8a12850b4a941a0872081a702748be8c0a807f26ec4fc810b13b9004e28780d28013283c1b7800914121b5c505866d13da142c4de8531248e475c4ef8a05066e2062004c36f0012180450885e10dae00fc28b838d0026142c4e591d9238628640b4835313e900fe05b8ea1007e026c04c89b4807f247c04e89228013280c508850d0bc21b5c00491c90026142c046905d062a272a004c00920ba428c4e589db1262271463182b108c2026405d843880131784286905d00120c5449880991389002685683b30c0e0a14190803f056202f433681df137200242ec8cc4864326dc677866d03be1c7c4ea85b113b10a1624e868d215a181c0df8925074e19b40ef83ff12522484398872f055a07d43a2875506420a1218ac9db12620ac418a43ff8cda077c4948cc5134500fe05e82b1013200fc256436f93ee1b94508435382823d1a011c1c506a6008c088843b085e0dbc95183ff105a40e43da8527034a158c26585030a8110ee011836f24460d4a1ffc6e315b1071601181c506dd0ee62e68052838b008c1878353254604440d283b9248e2e8c198856f179a2b4c2658cc504da1694397868d0e3a0f6c309860f0ba6071419389a087730bb4187435380460d4c1b7c6e717d90d8e30e854082b704f40ad435386a60c3c1b180230a76044401084cb2172140c1ff8bcc86c70c3c923836f0a76044401084cb00460d8c198850308760ee4537443b80462e8a1b7c0230a76044401083630662132c281836e86c7008c187853b02220084265852325960bb42b184730c020d8c26c8fad146a178c53b442f8dc62f4a1ffc13f14de2e8c1dcc33902b50dbe5ca8a57068a056a1b1c6e3174d056e0ad8c7686bf16046dc86f486a7491c1874331827e04f455e430f80461b6460e40a181421c7a184c987012e2c420c4c6d914f1008e3738022808b0d0c1ba83c480471b8c011804517f903fe3718a6a81431e7c8274045808a4a8c3718189008a008c08880a1186e132c07f90b91102441c5d6867117b604e41af40ff8996148c44080fe8143008c2b1853b0222011401084cb0a4606242a9868d004614042a087b50f721d4438e90b917b604fc0c5894109b20cfc4c0831d042625d2022c6e3004606240228bfd0dc62b843718111014218040d2813d244605a459b85e91e8d028628081110a7600842b1813d0996149c35e85410f7a1ed41d383a320722f6c37880bb014209c610f8974808b0624011804504bb1b8c5fe41b58dc62b3a022c04502220d8c26585230a02097413887130f6e06d42a042718dc618f212ec36304e2491c12e427da13e119c6df827c84bb117409e84cb0a0219c41848b37175a0e0c39291f30e7e0d3412e42718dc6491c265852301ff03fc28085410f6e1c4c26c8c0b1615011608883630996148c28092cb248e09c402287130f6e150422e8a2b156e10ec56140458dc60112138c4cb0a0204f4138852308ba1624396871306131174280867118ee2eb2138c7bd07461b320c4c02302b1056e081818882b31b8c36c8c3e8047008c1ea8111061e0694265802302b2185c224909f061204a47a1415982220c3c0d2802302b202a40b4812904e22534065826f1da905660d2815902b509c6187850102220694094861d04e10c3e187802284e3132c29185410f7a1ed41d3903904e225a2187c111034a132c18782ed065f05a47a142ed87661a7484f91c305da112430983551b720cb2187c139027e04f455f82ed87661a7495a91c282b72b242918b9b178609b4346856882b31a7484f860f0c262b242808b6117360e9c2d7872d0f32174c13981c517ed04a609f813d157502a616d83b90d3a11240ad404d854a4a0a011c129009a05641b08111071a22048e181a501521b64176845f1306259c01189ac85db132c29185010a821edc3dd87990e220bb41878273191e260a187cbb5066226b2176cb0d065e259a12dc1e304af07d47ac40a9871a0ec428d8cfb1aba21540e5404d82b204a41b08111034a132c1c6930301520a7412b86d906a60dbc22f86cb0d4a0c3c2e9804d027a0e8c39689ad0fde481c3178c6a84af0a741c688d3078e0a8c36c82ed08be254c4b389ad061e25dc0ce83850bd211d439682370fce1cf4217825a815304440d2838d26061b6412b835306de117c4a986a51306174c09e83a306723314396872f0e961d54054436fa42e0bb21a9c4cb0a022a7c4b383531631095e1c683c7242e0a8c176845f130625dc4b3830f06fa078c11b85e904ae1cb2176c4cb0a0215043da87bb20721c441768c8f061f254c97a897685db2a7c4b38b01017a1bc2094c15906c204440d2852309961b6419e8129053a0bb425f8121147a17a422f843c85db140439287130e7e1edc2a0845f12ce25dc1c285e924a904a619e82ed0242) (ReplayFast.packedGroup 6 0x4ac17e80b080bb045417380c900a9006e37382e700aa04540fe805d003a0a7408f813d003602a4197401b827a140c293861f0d9e1834082801b0e3e1c8c3cf879b03ba413a08fc52705ce015414e8c0114ce0fcc24580a9178d017614e84f30d9e1b9c14e84f30c3e08ec25285030a4e183400d871f0e2640e43db882d0a82116c080814701b61a8c02d811f0d660d5c2e6865700b9040636c810083fb007408a82e700aa0a7427b81e7877a185c2248d930d32016c12283df0b9a4282080cbcb09e62f1a033c391033e2f2c603812501b60ed40338c0d048604f408085a303fa1a343d341cb945a254c92f8a9e82d733145ed411585ce015490d86cc8167148c1f2401d85ce015400e81150c9202cc1878642822b0074173805502d60eec10980a70d7a068c0d0823d071e34940dc80bf0022045412f814a82d70b9c02a801d0426057601181c6822b0eec0d0823d071e349410980a70d7a14e405c864d034617e40f385d109024644220827481930a74212407d863a188a033c2db0cd20004181401d85ce015400e8067084a0f5479d82e700aa030c1dd80a70172186430d8d930532014c2e8858280cf0b9c02a801d07760a741c483c9052a02e40ac401d803a0b9c02a888105a21924212401d85ce01541dd9033003a008c36c81c70c921b9c500401d85ce01541dd807d07220074033815d0c92032408a86b481931a04064415d877640cc8b280a680fb0b9c02a83bb206645940e5903f014e11ec29b816b05b6057406d807d08da390206dc1470d0a1a0406d836d00b601fc8d3416b82d63454058846d1a99097e28c83f7025641c4250816b23a506e634280d90171007616d83bb03420e4400e81279c0a036a08ac42d1b3e0d9416f85b5053d01f603e92272189032623685c900b606e402e40678776045412f80c9241e019a02ac16505ca008402a8389070a113c8e1847f09a216ac21487310e8a0f3c16486d91262049c4e9444fa48e0152216c55f0ab61ab2214ccc5104e24a21c2c0550712470c010805502ca0e1409e9247094a05a40658ed50db208921c2d2470dbd0d8636c8ac4861b0ecc8198d9307b6183c30986511b0a014a02ac6e713ee1b340b282e500421b9c56484cb074e04f428187bd08b6129436c8bff015205a402a43058b5e1cb43cc842903bb1a3492e86770d69071e37386e313fd05960d280ab86c202ac01082e5038e00440ef816503ba1a5400885271be21cb438986d9067a12fc33f41dd838e077c43d8132838f10b40ee801103be0d7436c8a2d12a62a7c153845082cb0044216835d03b902ae0b2830506c20b9401083850022077c055835d02431b6406eca790a4e267c2588b3081571b6406582250266424400880dd0a4e0e9c0e3872d0e2612fc046830d24c614fc327846d0ad202ac58c869f0546458c1018071089d037600883a70a4e04846f880bd0e621d1436c80dd14790e1691583b302b1059618283610dc20b9401081110022059434385f5015a223486a4165819600440ef8133061a149c6f887310e8a02f408883a70db2059406ec5d308da15a406e86f0861b149c6f880bd033a1b6459c864f046e0a9c1c28bdd061a3c3206ec60701ba1972378c2a721d51b860ef81588caf171c3288657234e014a36fc6d915c51b7636e8ae2860b0d8401086d906091b763058ae086c3069436686e7019a0d8236ac237054a4892369c6e715911b3637186e717f91b2e37381b48b7b087c4d342e5969e0b9434b435d8712046c90c931d06ba1eb2172d24705c9125e1d181410f79033606684970a52183c2de46978db22df2223c447045d1996137896a863b1e8c93140218d9622040108b4e85cb1b9c5b04021863a008433286e70d9a1a5c5cd838b1bb6441c0a283bf0a7247948b286bd0342021c59e8371092a0b92366c665175e199434b86dd17591a5e18e86650dce47d45cd431d8cca25f4332831d0a760d9c5d6431d8042199434b9165167a376c8b280b90f56031c2e6818b83d617f2010c66512fa008433286e70d2e14ec0c589dd07d60d9c4f3418b8aa614e4366863709961a3429d844d07d60d9c5cc833f027e062c38c831c8d9b14ec1ea86d28d9719943738b9a804319944be866513c2199437386970d960efc92b853b0d9a008436886d506ce2c2a36ac5050996148c93187130f6e118c2a046d386ce2e82368c6e314a11b361ea86968d974a8c5cd46b7975a1b745d7446388c62eb2352c6d913d11a5e332867d8db22eba332c665262e1b9c12e8665015a031a050c0a121a506e623681b88443176c1104671a59a4baa335c4c717ed1996373866483771a1c0dd83ed087e1ac2318c2a70c61199644083608adb245413590b288f3118c5bd424f898e4a620a7c46314fd00ee01d90e88227441c0a29165029e14e435e81a10a3a044c127808909fa12042af85670ada1a4c06384788c6308dc318463d8d2e434231ac68725ce3f8435a86bb05be171c356462fa12233dc91845f58d0e34da2ecc39d0cf9092e0ce83a3198a1cb438986ef049612fa2dfc6170cc907b60f691cb0cbd16c63618f02862f050418b8cd48b4b0b540fa8cc502820c5a174c3810fde0ba2143c7570e8a0a1c8b245898e7e410a07cc35501f1003e007800b02dd08461088589044e08347fe45899fca086c7e64211a0323f6c1088ff68b03)) (q (ReplayFast.packedGroup 6 0x2f0c1368ac8828f1b9c00380cb028e1aac0d2826f13ee132c775414781961b9c003826f13ee2f0c19c8ee4828b0b14830401186ea0d0415e83c4800f001c00884f30d3614d42e982cb05ce1ac48da90be800f35dc00381cf0dce05142818381034a2f0c05c86070aa61a3406385f30c92148c0d781b3098e07ac11d81f5028e0aac14341b38172181c2a9868d018e156c2af86490a82116c5b0831703ea051c1518286835f15742ad87b50f6e1d443898147147e06e40d781ad01da0bc20a2c1a5036605120e7c007034a038437381cf0367112434681b31591073e00380e10dce05160d28bc316c20e3c56440079aee001c0d28523028a19242a9868d039e131c37381eb0476079c5e1423b824a26420f5c12516c5079e0a387530e26161c5f641cf8a060e04373861d0a821ed43db87510e263fd40a38a550b220f7a0a3c337063105160a2814708921a3436986e70367303c5e141478a7e051c37381b303ce2d4a0d9c38f1785051e98286e714462b1c4a6809904de10e20a2c5030a4605146eb81b30dce051c1b141b38dce288c4a68a930c3a01f20a2c1450dce187405f41458a464c1414081b30a821efc3b58ac9023f0dd41a083e0800f067c0d286bd05ce05140038649018e14e41df8609039e157c2e680871a46047c006837107260b2c0f590be800f131c29f823b1bae1124929868d09d613841f282d5000e0cdc54740078a76399419b86e7158e2b2c549811d0532126c2f481e31fa23f6c0038f628477131c29f823b07ae0f7c3738bc116a62f141558843023a146c046887b037a0e4c587423b8da61b9c0f3c337063a2d820a2c1a5028a19246eb844924a61a3427581b307ca0b5419b8a8f1cca0b542918a8f0a0615043da87b70f7e40e439e874b0ed6079c17590f71526253433b823a87cb1b9c5e141e78a060b5466282eb158e2a4c0f38aca85d70dd48fe4145828a06ce373861c828b05140d2852303660bac1f283d707be140c2c743e5871e4c147c243df8dce26121ebc6e7157506ce0a281a50a4606cc175c5030a821ed481c8281198a2d52140c6e7154506ce06581b305ce3eac329871507ae0a020d9c2cb15ee3e120a2c19f0d7a0b9c06385390aa60efc0e7855f010e348c6f19165028a047c00680890fd248b41b884fd072606cc1658af703d63d6c1758f18836f43cc75781b682031aa408083de87af422c10192430ace156c2bc42ff8db22c6217bc37d03c60d1417b42b387ae1ba417f4019856600640f1834d01a50f8e19c929c838f0b5411b81e3066e1ce20adc34502b500760e3801d05fd048e1de848f0246364c2a7859708cd0f5e3738ba087931b8c55b4391854a0e42019c0331eb90ee633d8134874b29245288bdb071e28aa1c8c1e3046e0e8416a833724521b0c39c4135898e04d21c7c33706390c16373830481ff1b9c07f43858db228b21b2c6d914bd0d262d584d10d4a0cdc190831d13b50cbe36c89d2862f016c18b431d874e169218bc6630cce183c1dc416f8db205ba187c6d9138900fe01f84dd0206041c532430986ae35ca034c0690aa502fe29180bf0a81051e3da87b720721c4c662814683cf0df40f343058dc62c8a17fc6e317410bf63718c0482df05bc51e42df8cd62fe215cc2d5066e0ae216ec4df032d03e616a80f885730e8c18b40d38706034a14cc2ff006509861d086d48003000413042738a1209ca055c4a501550a162ad841284bf0b945a8401d82e2007202ac2e700a905961738164848b05c4187415182be054401342438dc62eca11dc1e3038a181455e42178cc2295a0feceaf22c206620f3c67b0bd2078c27c41dd85aa2f6a0ebd161239639120e2c37d03c60cdc95e41bb8dba2a920dcc2e5254a2d8a0b7c1e314a5051e16e8bc0824f40ec8424125911e031a08fc14d24e1044e19e899e821316ec89a40f1821203c484240f9866e0e92070c11325be03e40a2840101c103e61dd82b9039e043c00284eb01f1045616a83a10cb504061b685dc81b7101c6e440d982360e440cf82db076a049c90440cf82364c7484892811ff6130c0b783488193180c59840bf8f6a40e46628bc281632c742638b1e815325844ad84c703be268a053c6e31509019e3228d591529017691890911ff64a040b740298d0206e2011c0990611006e00e801b05ce015482e81c71bae190a00ec01b05ce015402e801d017e00a427882c5089a029a00ec01b00460074008816900360b9c02a8067058a0f5a033c01b00ba007431b82e700aa029c36586bd077a364c09e8d0719620a1406c85f10c95017600d82e720ba015200dc6e7003604540e282e700aa0a744fb401b822a0b9c02a853b00360a7402e8643077a13cc6c99253089213ac34c805b048a02d42ab806680bb045417380550036190c1de8d9308921a6402d8245016a1a147db86c31f65006e08a82e700aa006c266805d0ba611b40dd405d853a14ec02e86170a52019e37381d680bb1b9c306401b822a006c37382e700aa007414e8cc908b203ec0f384f700ba149c0ce860d07e6140c23a830507560e8c0338bcb0f421bdc3f380db0f321ee421386b5091a150404f83e3042d017625281250dce149c14e8101074604ec19f87ec803704541738055003601743438519077a185c9298449019e364c27584ed0d32016c12280b50b9a0fd425084570b32) (ReplayFast.packedGroup 6 0x24c8e18f5d066e2d5204ac0af00a1024602892a305ce01441c6851d0126001c04881a50d121b640788051012a001c0f180b300ea38dc8c5846d1ec6089429f8ef6816708dc153837d000e13440ce83a7104e02f41c885ab075a1a8c1694095800e0f3c96f92ad0b3a41cc151808d014a137c0cb807107fa214c1b040918db203c402882e7071a14740498007028e0244265809501662a7a04ac0f1094a078c03a8e37231611b42324093a1e63abc0de4091800e13441978835033a37241d380bd06fa0a9c11b81e30a061cb439880930e7a1bbc1748745009a0b5c16c85d50bce0a0c04880950351051e28e838d05ce317c8af907323864bbc1ad810f010a01e49704051800e053c09a805102b606940a7863701e2001c62b830f07620b9c0b78345055601d4327823f06ca0b541d081f5046605ac0a3873682d731848b08d54829f01440ad81a518ae18dc078816b18ae053c392873f0762029c08187230e3a1c943888345055601d40c681870a7e04e48bd80e8814f0dfc00380a7065d056e0ad86d9000e2a020adc40502b60144019818a82b7014401980f1080a053c391871d0e4a1cfc003815b065e040c265818c82b70dfc053c2a7046e025c32a403381e2001c17380251ef60f3c1aa8373054607e419d803302de0d9419b81d71eb900ce05386d9000e0b9c5808b5d07720cdc0f180330b65029e00386d9014e214c58c40a7a4c608dc1a7405181e2001c02880a70c6e056c09a818b81e205ae003814f0e4a1c8c39f874d0db2276c5808103012e073c17b415b800e0b9c0ad830f070a05bc29383d308b614fc92d8f6482b7001c0a7871f0e4a1c8c81c87110e3a209c268810300ea0aac0c6853f01d6025c353414f8a0a001c92f8359065d029e00380a70b6e04d400386d90a0a276c265815a814f03c400380a7061e0e1426580b3827a37248db8326814f03c400382e70a0a029c2bd80b304160d22053c007014e1342059c505000e036c2bd832e80a3001c02881a50c6e1a5c95680f1000e02cc1c28365033a0e9c41382d50e5a051e36c92d7147902ce95680f101661b641bf85050336001c0a3871f2072209c54f8361046e47720a3d25f254a2d02059c6d906fe14140cd92ad000e051c54f81cb01660d820a3c4770a320dfc282819b255a03c400383a7104e1cb4399871324be08e40d682ff011a03ec16a849b06a20fdc11a80cb1ac6137c0c94051800e051c02881358db2292a028c007028e101402885b3026a045633b927e80a3001c0a385b701e21b6458092630e3e40e46628b5d022a01420a3c0f1000e051c0a783851b921cb420287ef000e1b6451e8a8709260a9c04985d308da0c8a0a7c405000e1b640a780db07722ba20a7c3b91681051e003814f070a051c105838f06c9051e0788007029e0e146e4872d074e067436c8a3d0a060a9c11b814705d1053e20286d901e2053c0038b38829f18c40a3c5df00a1049e03b86b8822b17b404f867503a503d62e983ed087e15a2078c007026500e697480f4800b06841c991e50232001424a40078072001c36640a789960d64081841f0e4501f6263807c807300e400385fa80734b3c01c4093904e02f41d384d8811f0e8c0a084b30f7901ce07391c1038500e6053853b071644c416186370316001c173811500720d9c1d24039831614ec1b383b3058644b40c5800700722aac561833703ea032c10f8efc80730b0c1c5818b03be0ecc00386bd0a0a18dc065821f00e606cc01c8be1071e2e0a039c479071e2f6a01cc2a30a460b9c21c803916b60cdc15c814122c6083c10e8ed91dea3c3c00792ae8073023c04c8093011a120c1bf850503360a8c29182e70aa2209c1d380730e5a1c4c0d680fb03aa00e43bc838f07ce2f4c1f68ca901e2049c66d8262822b14ec1b3800714fe001c10f869d213e001c17381150ade1ad208ac44d09da1a7484f82a3140e1ad43c985ad01da176c08a8275011a10e422d856d0ad5045627084eb2302076424d40a7831614ec1b381df034a062c003811503ba2b84281821703d605ac0a780a7028e2f6a10bc0d7042e2f6a06bc61901ae0c2c35a421787b61a34607416b996e1c7c81c816a83bb12b40ee41eb967e0ee451d41dd94fe0ee4618411583be06940c580070a060e040f581dd158628ac54e8115155507761c08503043e07745248aff08f22d6c3eb82d50495077659b88270e5a0e9c0ce81dd25ad07ae84f8a070b5a0b341af418b8dc6062a0f3c05f02cd06ce291824f2549062e00389a6816708dc9624007800e02cc01280b30c9242e430480c70b9a14e400383b305ce348c006818a8167079c00383b301660b1c89881af86ae10f2059c007076606bc98d80b303be06cc0f581a48367252c4a3894512660e040d941eb92de0e3c4c440b38166079e17680068167001c14283b30166185c1638309226106e635c86bb0b2a02d2059c1b9000e0fac0ef81a5035e02cc57c8b551486140c3628cc48167077c0598df10e5a0e9c0ce83eb03ce036c96b82d514b1079e1c78b12822b08dc08a41b9835e140c00383eb037228845488aa124be025c39287230e7e1d340e281cf8d8609620dcc381144e2a5c55f81b383360e420d7d2cf000d051e2638496817f2fbc56482df017d008e0118216800f001c1ea86e7131e1b9c0038611028e1124909868d13ee)))) (q (q (q (ReplayFast.packedGroup 6 0x841c68c5f23ea0f3c90c92cf23860a8c1cb92ef005201445548ae715362b042bf867b066e356c0e34051833a014400380ad0cf62e045ef80bd013d02b6056800716b22bf40a082d50d1e0cdc0e28749063502b600380bd013e2f62028c00712e626ac33d80508157001c05e8b78813f0e9c0ce838102820b543478cd5206e1cb4398872f0dde1d143aa827f10ad024604f809116f6142c36b8b7c813f024404f80ab0a160e340568af523861b7407c8ac2815b142c36b8ae28157027c0488acf0a161b5c568409f813e02440ce80bd074e02ac1c68c5f2392142c04683cf08860a8c3f291c3019602bc0568bdb05aa335439692d7166d02b636b8c330cf614240568b38815f0e348e191df021e03ec8e4850b18be0e9c05e852b015e028c0af81970272072439687ef01622f6c61882d50e960e0433d920c81631b5c61983810cf6124c18986291e222f52056c2370e7502ae04880a98a164c445fe409f8122142c04ac9a90dae269a048c0070ffa001c4c989af259e1b5c4d8408f855e0e6c68f8dc880b7001c5bc4055800e1ff2028c00712c6262c1be81c6809f001c985403f800e2692019c007187900a600389b115e62e3c2808beb017a0ae2010c00717f5007601f8a62803709bc4c7400780a20564373801d00a2013c00d8007056606d40108539005203540ae82650c5e459200ec0330d7a0144027801b000e0acc0da8305004200a41dd801d034637340a5403380aa0144027801b000e14ec15981b501fe00841e8801d034a048c2aa803305f9015600d898e80a301443738095009e006c564404f8dce013c00d825c80a3006c212404f8036109400d8051009e1124354869300aa116c02c805b0121016692984ed08921a4c30b824d0201015602784490d1a484c00d8055019a06940e680590dce0b7a02cc01b011e0f92027c0510036013c02c80918dce13fa02cc055039a013c00d80cd034a35dc37381bf017d013e028800705ca02f40df805908b6032c02740678d26016a02cc05500b2090405680b50d6a1ae434081e480b3001c17286e700a2209c3988745017a006c02a80cd034a0734281858f098e02c46bb826117890156373801b000e2e6a028c5590037006c0ac924700a2006c00386b707922fa401040518036001c35b80550716190400d80070d6e015402882e5055602f40ef81a5104e1cc43a2872f0eaa029c965800700b1015600d80550036014400386b703be069496786d101b6498c172871f2072118c6628033048612b402cc6e31731015600386e31615014600386e31301006e8fa800701520a7401080550156006c02880cf0d4e02cc028800701520a74010801b070a02ac17282a7046e498c318809707061c942ef87110e7e09540f080590ad2174c93f92430d0216d432e8c9d0451016691080a8803702a400d805923ea0d7202cc067015202cc1c4921704160b2402c85690ba6001c17280bd074e149c92182ab021a2e3202cc2c9041602a40038389242e02ac02880590ad249fc34085b480cf02cc00380a90712006c90b82e5104e059405580510c6a019c39786f70ad21a3404882ff0282168c36c8b40812302a40598051000e0e2490b82e500ce49fc34285d30ad2049c048846d0d82027c32e893b0441019e059800701520e2400d921705ca209c3988745017a0e9c0558165037e014412482a7046e036c14181f3019e18d403384c701ba08541b240dd875a08bc25787a68167014409940a980a2001c33e4051a59e491c02840a7828212d2028c3b32636001c5828007012a2ac400380a905ca077c0d280a700a102a61d982c7242e484c0d740a781b62932028c1df034a02541d9931b0782001c0288957128a0a7418681cd05ca09f434680a912c20e9c2d38958812b001c324802080a3077c0d280511aee253c04a872f0dee001c4be830d0d1a26240a085a3134102566628989000e484c13e897c80a3077c003817f039a04944bc8937129233143968713181601444bd401f86861dac37e92110089001e00f800702b102165198b1a80fb026c33c40678db22a1a00fc007003e109202cc45b1a89007e1f4801e80a311b407a40338a4601f2012c5d308da07bc1f68117083a018c04290b300b24aaa00fc007084a001c00f82e7004a0e341e782c923864bbc05984db00cd0096003801f00a209142d480f1006616dc09a80250c6e082c0338cc5066e1cb4190871310762dca012c007003e04d402880b70049019e36c8b5c804b001c00f80b303c603c415a850305ce497c04b87250e461c4439f874d0ba649fc33b91b5189e3ab475582310a7e03aa00fc0252546007a012c01f004a014400f8007048a03c40198491061e20ec6b380a68067315c01981a4803f47d40038051048a0b9c00f8067065e486462f83ad06b6214c17f4067800e014412280f100ce124443d84d080cf007c1c680f1000e0144173921918be0eb4977835b00ce096c1b04067800e067443d86d906fa0e445ea401f80a203c404a82a7003e069408880f100a20254153801f034a02dc00392ad0b3a03741b08067024307d419b8eb481bb001c43d8120812b001c353800701231b64413872d0e2646fc06e401f8a06001c1be823701220e14033801f24bd024606d887b03110146003809501220144059c6d91601014604a809103c60b9c028838d0a3a) (ReplayFast.packedGroup 6 0x17440fe85fc83b7076c014424b80b60b1c0274215806a0852016c28d0059091605a803e83f3470c1aa81f884874b8484e90f48483015c3fd81a4847f3a2476081831d9108ee7238ea101a23bba11cc55b193508de19e809714f1032606485e30bd230b211ac5e3146908ce2f085e3152908c63488ad8845f28ec2f48a7683e704f409f8ac281ab07cc30084731f5a438c06a422b856215420dac1b506560622110c18303c108668378332842f3ec42548fa4800f001c5414009800e002210ac0072291083e0038bbc8417001c9504203800e4be20f9c007185107be003923483d7001c82441e5800e35aa0f0c0072245077e00384d483bb001c4e441d7800e27420eac0071551074e0038c18839f001c4cd41cd800e134a0e5c00716b107260038a5c838b001c5cb41c3800e2f220dfc00717d506d60038ae68367001c50b41af800e2f7a0d6c007180506a60038c448347001c514419d800e2b5a0c5c007158106260038ab482df001c5664165800e27f20afc00717e105760038b0882b7001c5d24159800e27920a8c007173d053e0038bbe8297001c50d4147800e270a09ac00712c504ce0038b14824f001c54d4125800e2cb2091c007164104760038a688237001c53a4119800e293a08bc007127d04460038b6e821f001c523410d800e2d92080c007141d03fe0038c1081f3001c61540f5800e2e3a078c0071695029e26485ea80ff01fc1b6829e80a71afc36080528027142c009866d0b96174406e82031cf6174c06e866d014e428c4c780e18dca269a053c601059a2034053898903ea3fac15682a512c9029e05b82cd12da25d44aa863b056e3ae2009c0e10cda172c2e880dd040639ec2e98013014e154c05c86af209a4c341678b6101e22fcc15881f51aad03c65fe82b10bc207d47f540a78ba203740538aa5014e004c070866d0b96174406e82031cf614c42e985c301e242b422181df0c0e06945b480f5043e178452182bf19de1c9437c84610c8d03d666a872d0e2633bc52140f18196174c167826f16be2d9c15f8efb08c23c1c20d8e2904323c12053c01301c219b42e585d101ba080c73d85d3014e03c405e80cb055607d477d82cf21460b32078c0dd159e42b424e81f5209a1abc065821f0b623c02053c01301c219b42e585d101ba080c73d85d30562029c07890ad209a0ecc07a907b059903d60fa82b11fd6178456940f181960b3c1378c66814f004c33685cb0ba2037410185d3017a0ac406580f103be069466a87310e5e1d143aa80a681e302f415882cf18cd004e28585d10ba603c406e866d00262d52078c66d17b5004e0708e7b0ba6174407882b10cda2f3452c8abf08c2178400940f1856203743368531077e02e4826930d059e29546f18bc10bc2026475c40e18dca174c2e880dd16f6174c2e880dd05820f04167866d0b96080c3368db317b5037606c80db877a46e206cc3d9249903560038c3a819f001c53e40cd80ae06943fd800717f6015c0d287fb000e015c0d280ad0ae61ff205fc00710dd02b600386c68153208467240a3800e4bc4590409f800e1592048c00725b901760038b21056a264a02bc00500ae486c02b811b000a02449189091208e138402e83bb207e44040cc405d8122015c00280d90236129402e81928123001c02b924905f6001c02b92491326027c0038057249200144c98dd70159015e002923d017e142c02b80910db62eba048cb9b00af001491e80bf208a028c05f851713c6015c28586db01221b945ee80cf1365028e05480be80fb14cc1884057817e145c221854b09d6015c08e849b082e066202bc0bf099e02fc2a5800523da142c28b805706a606dc16880cd00fa028c1a082bd1efd028e1688601101a0f0a03ec2d10c02028c06a86d717e601f459140d598262c945fa85e10ce503361da928121b2094c14d902f0fee13d4345841b0d6a0ca40cb40a38c022034168895b0ce6265202bc05720620464051801702a102fe0038bab017e48f400240bf800e001401080bf0db6033406a80db187a001c3fe864915bd036e00387fd01b61124950868d16922f6206dc00717d60a2c5a540d5800e03343fe80210db602fc00282651bae2bcc5f580cf857a011a066c00700421b9436d80bf000a262c4d889af1bae1924929844912c62544275868d02821d843a9874b038a19dc33d90f7135502fe003800500421b6c37280bf0ffa001c80640bf800e26bc90989b0800b02fc9248005019a411436b8bac819b02fc2859249000a2eba05fc007000a02bc17d803e816b001c17d40af800e2eaa014d30f0bc617845944005805211140038b79000e001436380ae8167001c6174005800e00fc057802905ce1af40708ddb220e459429c83bf017204e405d8de30c0e154c3f4868d000a30bc00382af073619ec05882370e861bc42868bd08163001c59a40af800e00a49518bfa815b1b944d74051800e2f62014c029208a0144047c00715bd00a60288029011e142c048c6e50db62bd2047c0070dca2bc2028c08f208a00a4048808f00a2142c37286db172101461ce852b078202f41578051011a40c4701408f800e2de4014809107020d0404740918052024405686e50db6152c23889b2815b001c0488029013f1b6c4d84091800e142c4d24051817a0abc115862c805300a482280908053001c048838105ce)) (q (ReplayFast.packedGroup 6 0x66e0cd800904d20b2416382a303a62c9c03a81c7016e29bc1c1809704722b4c6318edd1c31071e95191c901962b4c05e823a8337074c1348265059209bc8f6836b076248ac5378b27179a30545d1819b07060e8433d81c684df0b1c0658ad3059209a413280b7017a29bc59380971d01099628b800504c909a61638b6884cb47640d2423b82e201d478d8e22847302f407287d50e1a135c2924237871211a210fc1411bea0ffa10bd2e123aa43d210ac52f0a96151c208906a836713940d9420f842e3d120e4c1c50392146413e81af04030d2c960401f86ea007a0f4c33d046d077e844829883b74a8c04740e3876e038a0ecd06d041d07463288264823f0aa408f400584ee001207bc4b701ed061632481e88227014c3bb40ab9e7202ac74340ed848e43ba068c1830401003e0078573009d00d60c2826e801f1a6c00986b88003000443286bb001e008e210842308d6100a007c4b90d7100062e9801310ca133c00780010a9610543579269079e424c43280ed004622049868c5703b2417411c81db1cb1008e357909302e2219401183892456435423483af04d2359431080cb006a269c2f789990bc240947659023042a407a01ac621047603447218e191c9638fc01a8485086e077a068c0d124ee3b92068c21f01a23a8a011d09310ca008a076c8652442008e0ec92e0800317442e986af099e004c03580230d460c9403b8001048e22041b580d280030eb4077812d071247341818d9f04d24174000862109f6333a011c06b004622040b485850a2643ec20a85a080d74a8c3fd922302d1008e09885630a261262007c4cf10ca004c2e885d30d6a46c415683af20ba486405b800f0a662204631836b079e202430091ad052a04c495f82a71cb203241b4806b03c63f7419b80231d661b24758400f899e0ab41d7921920ba02dc35a91b110ca004c2e585d301de152c1e783cb081e0d54300825301da0694005800f065a1f840e889a7101a387c36b811283a341741d7921900060744152420d9c5638941068e26855b172c6dc86b52362219497040ed879e46c41d7905d24320f2c300931f06ae475c07684ed0bba0a4c97042a7901a3962119c0090a9611bc50886d7087508c61198230854b18040648ea10aea08da14fc54d21f108de11b8b3085370af414d41779da205dc76c429b857e0aac5b3428b80be45043f58166832306441454185853606142b0429d886a3daa14dce7d02fa38d214cd13d226a0a6a081c103020a2c1a03fc89300fd05ae03691688233096c75d84311d79043e08c81e306fa09dc0388d03021e07240b5839085134aec961423984720a2435642918a5e20f2146c57514e2025c594428b82e600220ffc33f172506ce276854682b30d1c1a28150800f001c0a38159021606ca055c437086a3cca054c5c70d4218540ff85c0808b0af4022811b06860dd42ec828b0349011605a80af01560e741ba8343051a01142ec8763034a40e405481c10d5604ec028428d855e016a145c4f301590a1e16d83ad088d0a1601f91f500a90a0e95287db0925045e13f81171d0107d60f180b0821f07240fa810e80cb441c0329164823b04740a88379023104761ba837f02390a060ad801902b909fe055808e82df02dc08b8e96824b05bc0a8811d25f606b202ec2bd00b9045e2ba81170249096613b82a919da36ca01cc03906e1093683482f4826b04d40ae4007800e02ba124c3ed0841038e07182e1004d083e05a883b02a1034e0698008839f04f409f8abe836309641988bce831b475c09840d3826205b2051c1070992063200cc0a30492033400c81510232302c4f882b506ee1c941a6839d073e0e6c39f80d30312053c12f82bb0c92083a00cc0cd0042006406740a38136092405a80cd02360df40e780a300ba0474287824d03621c9439f8604849b0bbc2c48604839f0d0408dc0b5015d045e08d81cf013a045a08dc09b012e046a11bc249046e044a086cebf1d1605ec70d404b8b3e012c78a817d1e5502162ba8085012e298207fcbad0206093207ac0f5021a0ea407f40f5873e0e6c07a4219890e086213ec1c9038a07dc0d7426f9eaa39cc0bd901484cb004c31042639e923ed40be8f9884c3138c2a2425d866a27ac4ee425ba01e405c2198ec084b30cc409d8ad4830306147a141738b0209640b981811e85096672181771c65094e29784bb09c64762128cc1d0c162da20f2c1e5021a0e9c0b7424f873210ba126cbad020e2a120fec52b1b92154439680710e2609440cc4135946e040c09a80b1208a2a740fe8513240a2d341d5852d243a2d1409e925083fb28dc0588135208a2a7408182e702e204c459f8f1d254a132438f8723168a40e43a6824d03fa2c5a126c66d0d462d34933813922521604215841121f107f616a8339109504d60588533026a28dc8eb81fd034a49948228b3f162e19ec1f141fd8992411459f4135946e040c17381711e3a04c41b58a3702060d1409a8075239e1bb206cd1030a7a081a035c0d9058e0b0c1d792190a9607f4126824f099e0a44149860100d6094c59b82558bc22c9a129cf691f2e089c7dd406b816e180420d85cb081e1abc0cb806b040e05540d282531c3e3bbc0688e4684a7032400181d18d920742127c54b0d6a1aec849841b032d093616181fd0bfe152a06cc2c3075e42b48dc829301b2) (ReplayFast.packedGroup 6 0x1aa4224805900ce0182023c1e5011206d41c3852b008e087c12f4089838a06bc0c581cb25a24a9202ec24500b9007e04382a30056003c0d2803f048a007c0604087803200fc01c80930ba616fc071401f8072091400781a5007e04040228adb0312142433d92d9020e007c3ce403987aa441c09c9165005600fc12280cd006e024c29c83bf03421af432485531a46021c6f1868d01ee022401c80e90042147c10581c901e2214412f40f184ee03c42fb80f901ea114a07cc3ef018d03d600c804e81e3091413f80cb07d600dc1058ee481d71bac104405b888a016a060c15101820592074c6bd0a7213f202dc05b2546033401f40e78ba6013a060c0c1035902a61a380a880b7111401f80552546016a072c6db004102ee00a92bb02cd02c62258e8e8147178c12a409fa3c6306a04dc25b053a046204cc22f146e179411a4081820628da03fc6871b3500de6bb804e800f0024080809b0a92040404d800908de00dc5098a0d046626fc04089cd125600242888387138e0eac002800724be275c38f872920721fe4933809901fa171c2e6807e8103002401b89c7000a11bc98c860705e602044f7409b94221b5c048409988ba271a048ca13020239ec004403983420e5401c408187160f1a030c1d30056091408e8061019e008401f84890e261d94127805080c300ac6bb80de80b70f5406f4019803200ae00283ce803311c42368081003200840cf803f08b60914066800902b2016c0518091072608f40c28099077600ac0f780610ed201d438880e91cd602ec8874099807e011405f409188e211b401f80810032008412280cd0012056402d80a3013e02443b4845b01310246048809a813f09140048617012205640f684f30c923d6c0d285d9013d028e02d8471048a11b400c803f019a00240ac808100420b1432c8091014613cc3249253034a13842ec81b7033a049c04f85e91ed1028e238824508da020400c802100b60b14048803f019a00240ac845b01321da404dc3c500670e7c0194099801200fc388807501d602c404d80f880b711c4122846d003200fc066800902b2016c13f80cb1dc9016e238802100b613bc056406186f60f1202dc471048a11b400c803f019a00240ac80810042116c0e980af00b6047c03a87690ece1c4438e8c8f01d203ac05880bb011a0e4c0308161034a028c059851b037a03ec0c38139063e02b2030c05104b239ac03082f8803311c423681d308e200fc00c8099019d00660728471048a00fc23680e701e2048c00c815e81e311c4122846d01ca00fc0738281068205ba073c471010211b422d80f1019e0084122803f021e1c4407380bb04fe03d408887650e2607640e94111802202ba07ad16501e9043e392876903b2056c08f811081e311c4040803f08b603c421c80ce81f31b6c07c40f188e20b1411e80bb09ce037a072c471048a020401f846d001205640b78f7f058a19647cb80e51d2e432400a826704850396004803f00ea38f420b8f8d086e074a071c0cb04fe3b8a06fc0ad00410206238803f01c60204238803f20ba037a071c2ab00b5037e15a80b0810311c4040803e818b14bc8dd40c3a4ca0694060c0a3224e09ca054c25d13d607fa01ec0932476411401e4093a476020615e802080ff0ed46738cc1017604e403f405780ae069202ec1250385000e02e9045000648ec14d405d85460f3c0f5800380060a8c1e7803d857a024a001d045054610241dd83cf00ba08f40ef8245034a000c0a692610152065c0c988930186030401e808101c6174c3ba865e800710241dd823d03be19241e7820b1f1e3e4c25484a71e7a000c84981450c2a174c8a64093857e2ff2026c6d71589009671e8f9302f63cf2002c005208a00fa003c51125a2497a002c0e51112001c0728005004a0b1c16480e501e20b9c00380df018a043c0498381049601340d180bd01963b7a06fc00701e20b9c07282c9000a037c087c46d24b5037e164824b01e2001c049838105ce0b1c08a80df042e013408741159a0614f467640df84ae04ca002c24b000a088c0d240c5858e07e2049c2c903ea03c2012c2c90161001e07280070a3a457c1648007071a03c417380e50a3a024c951824b058e037c0ee80bd0ba600941ee80c51a19037e00392a301e20b9c16380df018a0f741c680e504961db4870808f017a388c76a817b1dd5037e003802501c9001e00380f105ce078c16481d70c4a04d2003c0f107020b9c12580e505920b1c08a925b1ec6037c71b929b24e63c5c00383071dba1192026c0970099037e06f807503ae051c026c04d1ace32da08ac46d01c903c612280ae81cb41141228625058e0b2407280b7033615d407890450496045c08d857503c6045208bc13502ba00240fc833b024204ca078d04501e1045674891c7239645847498e9f043a3862078c2c901ca0b1c06580b7022d03960e3824b058e03940048005034a4ab40cd81c7049609140728009000a069416482c70b3a03c40ae8853026503c612582a3022903960e382450496066c16382a302e2076c05e80f100ea4a8c07280e9011a116c98e8cfb07ba031472b40f1849602f41d382c90e1a1c3c81c873d1a5a16bc0e081a5027608e435582a101e108e6150813283b7076c0e3d2a3059247241208ffb25023c6c00480750ff606940b38e332446073a08ac1152519))) (q (q (ReplayFast.packedGroup 6 0xe405b86011d3a3b142548211094e3a3c8498fbe80bb02cc20d841700f201741e7808708d2470c1618ced0146042c35d40a39ef60f3c04384690586032c04e81711dda3b3c77381e11dd501761e780b300fe491c919915708360e2c078404d879e02cc043806100ba01fc044924701ca455c20d804d0d7613d4045858d0b2a084204fc1430d75020e051809e805b00b484e404181e6021c059803f07f61ae4041869f2206010411b80f1a2c217f2020c0b300f600fc1fd808f09c603f40a4820518ae021c1e780830d721a7c88180f120ba032c02085fc81e7018420d80b3833200040cb40919f0a3c647c382211f01009e0798c33010e30fc04a808d00c22b8c290845b13520244540838d004e001411583cd075e2df2048c0611352116c0798c33011a1484275809515c601cc0438c3f0a2203d45ee814107463314928872d01f61c4c3f780b30cde497c33b8baf16720934942905d012218fc0fe8b7c81eb26a40438c3f238648841c58baf1a762ce2079c087187e03cc54080f517ba470c910838b175e2ce42f1828281eb03cc5408087187e03d4571888101ee2ebc22f8c1c81eb03cc54080611352116c97d8cc5175e1cb41c483cb079e1c4c1d782a310f22df40fe809081e7129402b805b01ea01ac91180f31a25042e8d885fc82034a6c0964025804a042c208803302020692085c0ff1f210206300823f01023a12083c27b215602da00fc01f183503fe22d806081e7073c0d2401d81fe1b9400e40bd83e62f9409d8aec810303fc2f180808117269c2f08998805703cc05e802b0cca039436d8224805703cc07282250056022a079c57115b5011e09e804681c72ffc3728c3e81a311dc07940ab81a202aa04ec22501171b5c2de4041859a099c045403f808200fc030404180ee017c03180fd09c6015201fc07b0822106c0838fa5007e3e740b884a5007e063c02081551f4615f410c81cd0f521f2c10d8f292206307c2cd8f370b8a189c11682271e6a3cb450a8f228083402c808901304323cc201fc041082e00fa020c0410216165c04e80e2821710347b0810b081a3e3a085c419081a089c7d2401f8dca1b5c5fa4011803e0042022c0450021041e10a80108207090400841019cce004207ec455002103e68b38010818b031400840f7851e0042000c0010021008e011801080d701ac00840f584660042078c1b3002103be129801081d3063400840e785220042072d1e70021038e14f801081bf098400840138026004206ec0dd0021036e3fd801081ab036c008407d80fa0042067c443002103363a78010818f07c400840c3852e0042060d24d002102fe3368010816b127400840b38c660042057c7e5002102b626780108153477c00840a58f4a004204ed3230021025e6318010812b0dac0084093a3920042047d1d9002102368eb8010811348140084087a08a004203fd0ad002101de297801080e7144c00840718a620042036c5330021019e235801080c3152c00840558a8e0042028c5430021013e28b8010809b1454008403fa1f6004201bc0a904b900ce7c98f3d09523e3a010c50b002300fc008802b00a9004601080ad00aa00440bf8055006602d4008803d04160dec1e287650e2600dc02d80c7019e1a0c83686ed01f6127c1fa81d2806f015400781a5007a0dec01980b504160f143b1903900a23314047403380660e741cd8399006e1924909818a808f04fc02681f2800b013c28b91d900ce013c03082c3008e08cc8ef850b000a009c951806c80cf013c8e4806104d60b0c0238233011a142c00282a3004e4a8c3fd806b0a96110c31081a508b6148409e806700e63d1c7a4862904e101b631080cb0376098c077828b1c91019e05e928b1b910186002923d0599011e120804e804f0184013805700ea0402013c075004e018403880470201009e030802700560a1406a402780c20e34951916b00ce01dc847806d00fe009c03880e7049101fe03080b480ef019c03080590201013e002804e80cf41cc052838d0eda01c416e406180ea0904119405980e200940bc8180808f446c02b4027a0e645ac3b680a501de4384013815300ad00be01f802f23ce017200fc63d075a0dac1c4868705b647340ab807f025604dc35d83030d42223c50a918d003e01dc82e84fb03a2333a017c0471312019c01589a7007e19b401786d71306042c4d6402f805e00fc01592cb00b219dc33689a713321b5c030402f80ce00ac0d38131005e00fc33689a71332470c1c580b7101a180474486d70679019e910802b134e011c92386d7131901861808966808f011c02ec02b0129016601f854b0d76106c0cc8001032d011e92381a7008e0ecc01f853113320f2c01591d7071625fc4b0880d0c0202dc04e83371d81011e92383b313320f2c1c5895f0a0e25f2022c68700261aea01cc575164e025c537403783aa072c85c80df0056013a00fce950225004612280af004202cc01c8037002200fc00f86db0186052a01cc01f004200e4008802101660cac02d80ce80731b6c0df4037848a00fc06680cf0126007c01080e5029e06a40fb83410401004601f8037003e00440d486db0359004608d80cf003e4a9438987650042080c0084037804200fc066801f017e00fc00f80450629007e01c800f034a00ac00f8057007e00dc02e8245019e021c1518019008e) (ReplayFast.packedGroup 6 0x2fc0158013015a003c252800d0016002493d80230b9d002e0068001000e00ac00980ad007e050a001c0030016003600784a502d612e4063400b800202fc015800f094a000c0348013015a002c06e8007200e3d4404881cf0011002e001800f094a156c89a908100c602b40058103002a0064721400b815a003c252855b2102018c0058017004a008409781908007000c0068f3b00563e12006c003001a00bc3548013017e03647e5400d817e02b40008f4300360034004401b8026006c01984208037004c03084170056006c02e90068037000c06e8013015a0fc48d780c1052639fa006c00f094a04a4372802c8007009400980ad0006108400d80b9077e00a41fc800d0039000e001801b8196000400d8eea800700040018d188037006c372801e801f00c40d2800f006a000402240358db601aa018c001034a003c989402f801e02fc0b440198aee0062016c087017900460438010805700f400c4029810e1c5a013c2e30031007e04385bc800b0014018401d800a348a001c019000601ec01f807d000d0066000898f010e0382008c01d06dd001e04382ce80030014046800500021aec0618007019e00e40089291080646c425184210ee208a2008c01102da00640038039003e462476e8096803f000435d801f0d0a00e400c8087002202948c580270ade01fc04e401f800a007c01c80c3019e432400c80010fe2021c008800709ea0e2444084c504f246248c582cd04ea01bc04e8027805200ec76981751e19007e01c922700be43c4008401980021aec008816d0032165400080070032156c88185fc80330ebc000922b09e90006008800100f205b2000c0050022033c01c80012522128c07f8019081e00d200cc0050002029400f80c3002200e406792910946021c00980190b96001c1038043009e012493e8075000a004405280c3010e033c106809d20ba009c0868e1702fa387200fc0050002004401c80cf2522128c0438013014a001c0d280471c66000402c8011800a00e402a4007800a00e402a8005000e1a8c35c801102c6021c2e886b524ca0eb405f80cf018600042e58053005a033402880df09d2031407f802b08161a2c2c6858b205e007c07581070156026a016c0070d461ae420780ee80570e248e6802d10c10046260840f01cd001e0568007010e00ba003c0050056004400380cf007202dc00a905d050e1ecc1448172805f4b2c017403b80523b6a00cc005019e00644d3402f800a00ac0088007017e033c01780fb034a180401380b10116032404c82310c561cb438981ab003d00be002802b0022001c05f80cf034a1804013823f046204f47468e8303063a2a015c005000e0eb405f80cf0072025c07b809511020f2c04380d301d20e2c01d8081004f07a401380a3134d009e2ba86d718350046003801102da00e402d4011800a00e412380cf01da004485b4025800a023200cc02f0dae250a002c077034a021c00289a70dae009a002c06100ee015c003803909c213ac1e78005003200ac8788059004a206c20b847d22de0402015c07700ae001c00080648033015c03083cf000a019c03b8007007201b40158169000202ec8e1922100320e2c2ba80808057015c03083cf000a0a8c22d8077000e00e4036852121e201640988389244201c41e584c9072e0ebc56d802b0bad01c60368057007201dc0b4800700e2011c7a1406b810e30fa013c07700ae01c40138c3880af01c4026c04d00ad019627580f9082e05b202dd29b03cd01560618008809f034407e4045810e2ff2003c039000d00a60bb818302fa3b3200fc0610033007c00c8c1b0dca2fb200fc01f0032306c36b8c1c803f00e4004801f017e003c01481b1009e011400781a50a5602fc032805500b6295a032c0190b720b3406e85d120b5011600781a50a5602fc01c80091332116c0228a5700aa0f4c1098a40808b003c0d2852b016a1a3405f80390012266422d83870142016c022821307a62daa02dc0390012266402a8b9500ea07ea02ac0b50d1a00e4004826d1745013e4cc8039001202fc00781b1034a289455e838700ea0cfc0fd80a7155e011456d40298072029404b806500524174338401f8032013c010801e809f016c00c81030012306c4cc80cf000a00841c6806b2446036c04f83cc805300a402781030012020c02a4029816e01cc4cc801918361b9436b808503d200a4044408382e2266400c8c1b00e201b403b801f010600140548093071a4a041e690e5075a027e1d781b1015e09447a4408380e2006460d80b7014601ce00c860101063a82014c0190c02266460d8039001213840278073016e00a404f8fb3046a041436b8f1d0192491c07440298c020a340148ea0813f013c05b80190c0213240d2809f001e028e36b81e8813f3a8431c8e9f081e10540778e990d5e12147524091807e017404f8e770121027e3b8911b2279024601f8e3a811f12e40ca908280bb00fc2e1842300ce027a01fc0ff011e01740518091011e01740518171007e4002051c4171f05023e07f841b1f0501e620d806080bb063c019403f9ffe400c0f08f2a806700fc030841108360694107803303261aec8d882272265015e04380e2809b021c36b86db17f901068d890be807f00fc04783fb097900e6030804d008202cc02b8087034a019c208841b00ba0e2c1c491610106)) (q (ReplayFast.packedGroup 2 0x1600180c101aa037400980bf000200ac35d80d70b261a140028131002200dc7954005801e129401f808f0841000e00986bb0006004c0568001001e1294015800700160014081803f01223d4c25484ab200a40240849083002a009a002c00b0002001c05f8005015a002401580130082012a005c001000e) (ReplayFast.packedGroup 0 0xc000804c8007004c00180c10c3206e40108003000a030414980130bf9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26657 : (runProg 6 (evenMask 217) (s26657,get4 s26657 0) p26657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h64 h72 h80 h84 h92 h100 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3980 u72 72),(R (R Z7636 u92 92) u108 108),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),Z5011,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5732,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R Z2784 u126 126),(R Z6644 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4336,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z5171 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2133,Z6008,Z2133,Z2133⟩,⟨(R u124 Z2976 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,Z4651,Z466,Z466⟩,⟨(R Z1354 u92 92),Z5430,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),Z6216,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩,⟨⟨Z580,(R Z4834 u72 72),Z580,Z580⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5567,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2527 49),Z6430,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3647,(R (R Z7424 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u72 72),(R Z7798 u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z1001 20),Z5059,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5798,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2837 u103 103),Z6732,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z270,Z4427,Z270,Z270⟩,⟨Z1200,Z5223,Z1200,Z1200⟩,⟨Z2187,Z6052,Z2187,Z2187⟩,⟨(R u124 Z3034 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z500,(R Z4734 u72 72),Z500,Z500⟩,⟨Z1386,Z5459,Z1386,Z1386⟩,⟨Z2382,(R (R Z6293 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3452,(R (R Z7200 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z6476,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3718,(R (R Z7451 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5106,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,⟨Z2856,(R (R Z6785 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z340,(R (R Z4522 u39 39) u103 103),Z340,Z340⟩,⟨Z1221,Z5253,Z1221,Z1221⟩,⟨(R Z2239 u108 108),Z6090,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,(R Z4764 u72 72),Z531,Z531⟩,⟨(R u20 Z1424 20),Z5493,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2457 u16 16),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3533,(R (R Z7299 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z745 u16 16),Z4915,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨Z2626,(R Z6520 u92 92),Z2626,Z2626⟩,⟨Z3767,(R (R Z7484 u16 16) u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4222 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,Z5139,Z1122,Z1122⟩,⟨Z2046,Z5977,Z2046,Z2046⟩,⟨Z2889,Z6808,Z2889,Z2889⟩⟩,⟨⟨Z369,Z4604,Z369,Z369⟩,⟨(R u93 Z1292 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2313 109),Z6136,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3274 64),(R (R Z7069 u16 16) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z557,(R Z4806 u72 72),Z557,Z557⟩,⟨(R u93 Z1491 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6366,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R (R Z7402 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z883,(R (R Z4983 u39 39) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5689,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 Z2748 62),Z6564,(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3854,(R Z7520 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4000 u72 72),Z7676,(R u1 Z18 1)⟩,⟨Z988,Z5025,Z988,Z988⟩,⟨(R u100 Z1845 100),Z5738,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2791,Z6660,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z5178,Z1172,Z1172⟩,⟨Z2152,Z6016,Z2152,Z2152⟩,⟨Z2992,Z6912,Z2992,Z2992⟩⟩,⟨⟨Z476,Z4660,Z476,Z476⟩,⟨(R Z1359 u92 92),Z5438,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6246,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),Z5573,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R (R Z7429 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4079,Z35,Z35⟩,⟨(R u20 Z1005 20),Z5068,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1905 109),Z5807,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u64 Z2842 64),Z6736,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z290,Z4451,Z290,Z290⟩,⟨(R u20 Z1206 20),Z5230,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨Z3042,Z6947,Z3042,Z3042⟩⟩,⟨⟨Z504,(R Z4739 u72 72),Z504,Z504⟩,⟨Z1406,Z5474,Z1406,Z1406⟩,⟨(R u45 Z2394 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,Z7218,Z3458,Z3458⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4882 u39 39) u72 72) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6488,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3730,(R (R Z7459 u16 16) u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5111,Z1095,Z1095⟩,⟨Z1966,Z5856,Z1966,Z1966⟩,⟨Z2867,(R (R Z6789 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4531,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1242,(R (R Z5260 u39 39) u103 103),Z1242,Z1242⟩,⟨Z2246,Z6102,Z2246,Z2246⟩,⟨(R u64 Z3216 64),(R Z7017 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z542,(R Z4771 u72 72),Z542,Z542⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6330 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3563,(R (R Z7303 u16 16) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z750,Z4932,Z750,Z750⟩,⟨(R (R Z1654 u92 92) u128 128),Z5658,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u100 Z2660 100),Z6534,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3795,(R Z7494 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4228,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z5143,Z1134,Z1134⟩,⟨(R (R Z2055 u36 36) u39 39),Z5984,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u49 Z2895 49),Z6815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4623 u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,Z5297,Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),(R (R Z7074 u16 16) u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z561,(R Z4814 u72 72),Z561,Z561⟩,⟨(R u93 Z1495 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6382,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R (R Z7406 u16 16) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z929,Z4990,Z929,Z929⟩,⟨(R Z1735 u36 36),Z5698,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2754 62),Z6584,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3866,Z7572,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7698 u92 92) u108 108),(R u65 Z22 65)⟩,⟨(R u20 Z993 20),(R (R Z5032 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1851 100),Z5746,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2817,Z6692,Z2817,Z2817⟩⟩,⟨⟨Z250,Z4367,Z250,Z250⟩,⟨Z1180,Z5208,Z1180,Z1180⟩,⟨Z2161,Z6024,Z2161,Z2161⟩,⟨(R Z3023 u60 60),(R (R Z6932 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z488,Z4691,Z488,Z488⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6256,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3395,(R Z7124 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4852 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z5583,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),Z6456,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),Z5090,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1936,(R (R Z5819 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2846,Z6752,Z2846,Z2846⟩⟩,⟨⟨(R Z294 u72 72),Z4466,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1211,(R (R Z5239 u39 39) u103 103),Z1211,Z1211⟩,⟨Z2211,Z6070,Z2211,Z2211⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6955,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z508,(R Z4750 u72 72),Z508,Z508⟩,⟨(R Z1410 u92 92),Z5480,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,(R Z7239 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z696,(R Z4897 u72 72),Z696,Z696⟩,⟨(R u93 Z1582 93),Z5632,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R Z6500 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3741,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4160 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,Z5123,Z1111,Z1111⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨Z2873,(R Z6795 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z354,Z4552,Z354,Z354⟩,⟨(R (R Z1253 u72 72) u84 84),Z5267,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6118,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R Z3260 u128 128),(R Z7042 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z546,(R Z4779 u72 72),Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),Z5516,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2491 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,(R Z7336 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z774 u80 80),Z4961,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5675,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z6544 u108 108),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3816,(R Z7501 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1143,Z5158,Z1143,Z1143⟩,⟨(R u100 Z2073 100),Z5992,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2933 113),(R Z6829 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4631 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z5303,Z1328,Z1328⟩,⟨(R u109 Z2321 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R (R Z7078 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z565,(R Z4820 u72 72),Z565,Z565⟩,⟨(R u93 Z1499 93),Z5555,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6404,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R Z933 u84 84),Z4995,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1752 100),Z5720,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2770,Z6594,Z2770,Z2770⟩,⟨Z3875,(R Z7580 u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u72 72),(R Z7718 u92 92),(R u65 Z26 65)⟩,⟨(R u20 Z997 20),Z5046,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1860 100),(R (R Z5791 u39 39) u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2828,(R (R Z6716 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z262,Z4396,Z262,Z262⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R Z2183 u108 108),Z6036,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3030 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z496,Z4708,Z496,Z496⟩,⟨Z1382,Z5453,Z1382,Z1382⟩,⟨(R u109 Z2360 109),Z6278,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R (R Z7190 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z4868 u39 39) u72 72) u103 103),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),Z5594,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R Z6468 u108 108),Z2574,Z2574⟩,⟨Z3708,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),Z5096,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,(R (R Z5827 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u64 Z2851 64),(R (R Z6780 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4510,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1215,Z5246,Z1215,Z1215⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z6977,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z512,(R Z4756 u72 72),Z512,Z512⟩,⟨Z1416,(R (R Z5487 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2424 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩,⟨⟨(R Z720 u80 80),Z4909,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5639,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),(R Z6510 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3760,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1118,(R (R Z5130 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1976,Z5964,Z1976,Z1976⟩,⟨Z2882,Z6801,Z2882,Z2882⟩⟩,⟨⟨Z360,Z4595,Z360,Z360⟩,⟨(R u29 Z1261 29),Z5281,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2298 45),(R Z6126 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7057 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z551,(R Z4801 u72 72),Z551,Z551⟩,⟨(R u93 Z1487 93),Z5527,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6354,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R (R Z7398 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4973,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5682 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3824,(R Z7516 u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4316,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1154,Z5164,Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z6000,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2952 62),(R Z6834 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z455,(R (R Z4636 u39 39) u103 103),Z455,Z455⟩,⟨Z1341,(R (R Z5423 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R Z6192 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩,⟨⟨Z573,(R Z4826 u72 72),Z573,Z573⟩,⟨(R u29 Z1503 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),Z6412,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,(R (R Z7418 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z943 20),Z5005,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1763,(R (R Z5726 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2779,(R Z6632 u108 108),Z2779,Z2779⟩,⟨Z3879,(R Z7585 u92 92),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3984 u72 72),(R Z7637 u92 92),(R u1 Z6 1)⟩,⟨(R Z984 u84 84),(R (R Z5021 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1789 u36 36),Z5733,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2785 u126 126),(R Z6646 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4338 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1169,Z5173,Z1169,Z1169⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R u124 Z2986 124),Z6901,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z471,Z4652,Z471,Z471⟩,⟨(R Z1355 u92 92),Z5434,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6218,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3355,Z7104,Z3355,Z3355⟩⟩,⟨⟨Z581,(R Z4837 u72 72),Z581,Z581⟩,⟨(R u29 Z1508 29),Z5568,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6432,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,(R (R Z7426 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4036 u72 72),(R Z7823 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),Z5062,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5802,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R Z2838 u103 103),(R (R Z6733 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z281,(R (R Z4439 u39 39) u103 103),Z281,Z281⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨(R Z2188 u108 108),Z6054,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z501,(R Z4736 u72 72),Z501,Z501⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,Z7206,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z6478,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3719,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z5842,Z1962,Z1962⟩,⟨Z2859,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z343,(R (R Z4523 u39 39) u103 103),Z343,Z343⟩,⟨Z1229,Z5254,Z1229,Z1229⟩,⟨(R Z2240 u108 108),Z6092,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6994 u108 108),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z536,(R Z4767 u72 72),Z536,Z536⟩,⟨Z1425,Z5494,Z1425,Z1425⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3536,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z746 u16 16),Z4916,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1624 64),(R (R Z5655 u39 39) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2628,(R Z6524 u92 92),Z2628,Z2628⟩,⟨Z3773,(R (R Z7486 u16 16) u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4223 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R (R Z5140 u39 39) u103 103),Z1125,Z1125⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨(R Z2890 u128 128),(R Z6811 u108 108),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z372,Z4608,Z372,Z372⟩,⟨(R u93 Z1293 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),Z6138,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7070 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z558,(R Z4808 u72 72),Z558,Z558⟩,⟨(R u93 Z1492 93),Z5535,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R (R Z7403 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z894 20),Z4984,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R u62 Z2749 62),(R Z6574 u108 108),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3855,(R Z7546 u108 108),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u72 72),(R Z7688 u92 92),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z5028,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1847 100),Z5739,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2796,Z6664,Z2796,Z2796⟩⟩,⟨⟨Z244,Z4351,Z244,Z244⟩,⟨Z1173,Z5179,Z1173,Z1173⟩,⟨Z2157,Z6018,Z2157,Z2157⟩,⟨(R Z2997 u126 126),(R Z6921 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z478,Z4671,Z478,Z478⟩,⟨Z1360,Z5439,Z1360,Z1360⟩,⟨(R u45 Z2336 45),Z6248,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,(R Z7120 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z590 u16 16),(R Z4844 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1528 93),Z5576,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R Z6450 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3674,(R (R Z7432 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4091 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),Z5069,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1906 109),Z5810,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2843,(R Z6737 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z291,Z4452,Z291,Z291⟩,⟨(R u20 Z1207 20),Z5231,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2199,Z6064,Z2199,Z2199⟩,⟨Z3044,(R Z6952 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z505,(R (R (R Z4743 u39 39) u72 72) u103 103),Z505,Z505⟩,⟨(R Z1407 u92 92),Z5475,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R Z7227 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R Z693 u16 16),(R Z4884 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),(R Z6494 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨Z2869,(R (R Z6790 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4539,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5261,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2249,Z6108,Z2249,Z2249⟩,⟨(R Z3237 u61 61),Z7027,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z543,(R Z4772 u72 72),Z543,Z543⟩,⟨(R u29 Z1473 29),Z5502,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6332 u16 16) u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3564,(R (R Z7305 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z771 u80 80),Z4936,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5662,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6536,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3799,Z7495,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4231,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,Z5144,Z1137,Z1137⟩,⟨(R u100 Z2067 100),(R Z5986 u92 92),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2921 113),(R Z6818 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4627 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z562,(R Z4815 u72 72),Z562,Z562⟩,⟨(R u93 Z1496 93),Z5552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R (R Z7407 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z930 u84 84),Z4991,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1736 u36 36),Z5701,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2757,Z6586,Z2757,Z2757⟩,⟨Z3868,Z7573,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R Z7699 u92 92),(R u65 Z23 65)⟩,⟨(R u20 Z994 20),(R (R Z5035 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1854 100),Z5749,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2818,Z6694,Z2818,Z2818⟩⟩,⟨⟨Z258,Z4368,Z258,Z258⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨Z2170,Z6030,Z2170,Z2170⟩,⟨(R u124 Z3026 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z489,Z4694,Z489,Z489⟩,⟨Z1370,(R (R Z5446 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2356 109),Z6258,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3397,(R (R Z7173 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4854 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1010 20),Z5091,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1937,(R (R Z5822 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u64 Z2848 64),(R (R Z6764 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4467,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1212 20),Z5241,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2212,(R Z6074 u108 108),Z2212,Z2212⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z6957,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z509,(R Z4751 u72 72),Z509,Z509⟩,⟨(R Z1411 u92 92),(R (R Z5482 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2412 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,Z7249,Z3465,Z3465⟩⟩,⟨⟨Z716,(R Z4900 u72 72),Z716,Z716⟩,⟨(R u93 Z1583 93),Z5634,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),(R Z6502 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3756,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4170,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z5126,Z1114,Z1114⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨Z2876,Z6796,Z2876,Z2876⟩⟩,⟨⟨Z356,(R (R Z4589 u39 39) u103 103),Z356,Z356⟩,⟨Z1254,(R (R Z5277 u39 39) u103 103),Z1254,Z1254⟩,⟨(R (R Z2267 u36 36) u60 60),Z6120,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R Z3261 u128 128),(R Z7046 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z547,(R Z4783 u72 72),Z547,Z547⟩,⟨(R u93 Z1484 93),Z5521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3574,Z7337,Z3574,Z3574⟩⟩,⟨⟨Z776,Z4965,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5676,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6546,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3818,Z7507,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4251,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1145,Z5159,Z1145,Z1145⟩,⟨(R (R Z2080 u72 72) u103 103),Z5994,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),(R Z6831 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4632 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5306,Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7080 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z567,(R Z4821 u72 72),Z567,Z567⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R Z6406 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R (R Z7415 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z936,Z4996,Z936,Z936⟩,⟨(R u100 Z1753 100),Z5721,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2772,Z6606,Z2772,Z2772⟩,⟨Z3876,(R (R Z7581 u92 92) u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u72 72),(R Z7741 u108 108),(R u65 Z27 65)⟩,⟨(R u20 Z998 20),Z5050,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1863 100),(R (R Z5792 u39 39) u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2831,(R Z6720 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z263,Z4406,Z263,Z263⟩,⟨Z1195,Z5217,Z1195,Z1195⟩,⟨(R Z2184 u108 108),(R (R Z6042 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z497,Z4719,Z497,Z497⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R u109 Z2362 109),Z6280,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3433,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4871 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6470,Z2575,Z2575⟩,⟨Z3710,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,Z5098,Z1065,Z1065⟩,⟨Z1946,(R (R Z5828 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2852,(R (R Z6781 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4511,Z300,Z300⟩,⟨Z1217,Z5247,Z1217,Z1217⟩,⟨(R Z2236 u108 108),Z6082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R Z6982 u92 92),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z518,(R (R (R Z4760 u39 39) u72 72) u103 103),Z518,Z518⟩,⟨(R u20 Z1418 20),Z5488,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2435,(R (R Z6318 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3527,(R (R Z7293 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z721 u80 80),Z4910,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5642,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),(R Z6512 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R (R Z7474 u16 16) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4203,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,Z5132,Z1119,Z1119⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨Z2885,Z6803,Z2885,Z2885⟩⟩,⟨⟨Z363,Z4596,Z363,Z363⟩,⟨(R u93 Z1281 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z6130,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7061 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z554,(R Z4802 u72 72),Z554,Z554⟩,⟨(R u93 Z1488 93),Z5528,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6357 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R (R Z7399 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4978,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5683 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3829,(R Z7517 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4322,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1155,(R (R Z5166 u39 39) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R Z6002 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2965 62),(R Z6836 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,(R (R Z4646 u39 39) u103 103),Z459,Z459⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7095,Z3337,Z3337⟩⟩,⟨⟨Z574,(R Z4829 u72 72),Z574,Z574⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5562 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R (R Z7419 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z944 20),Z5006,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1765,(R (R Z5727 u39 39) u103 103),Z1765,Z1765⟩,⟨(R Z2781 u126 126),(R Z6636 u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3881,(R Z7612 u108 108),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3991 u72 72),Z7654,(R u1 Z8 1)⟩,⟨(R Z985 u84 84),Z5022,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1800 100),Z5734,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2786 u126 126),Z6654,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4340 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,Z5174,Z1170,Z1170⟩,⟨Z2150,Z6012,Z2150,Z2150⟩,⟨(R u124 Z2987 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,Z4654,Z472,Z472⟩,⟨(R Z1356 u92 92),(R (R Z5435 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2333 45),Z6220,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z7107 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z585,(R Z4838 u72 72),Z585,Z585⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5571,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4047 u72 72),Z7843,(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),Z5064,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5803,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨Z282,(R (R Z4440 u39 39) u103 103),Z282,Z282⟩,⟨(R u20 Z1202 20),(R (R Z5227 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨Z3037,(R (R Z6943 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z502,(R Z4737 u72 72),Z502,Z502⟩,⟨Z1402,Z5463,Z1402,Z1402⟩,⟨(R u45 Z2385 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,Z7212,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5620,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),Z6480,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3726,(R (R Z7455 u16 16) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z5109,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5846,Z1963,Z1963⟩,⟨(R u64 Z2860 64),(R (R Z6787 u16 16) u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4524 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1231,Z5257,Z1231,Z1231⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7004,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z539,(R Z4769 u72 72),Z539,Z539⟩,⟨(R u20 Z1427 20),Z5495,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6326 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3540,(R (R Z7301 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R Z747 u16 16),Z4920,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z5656,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z6526 u92 92),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3793,(R Z7490 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4224 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨(R (R Z2052 u36 36) u39 39),Z5980,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z2891 u128 128),Z6812,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4619,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,Z5292,Z1304,Z1304⟩,⟨(R u109 Z2315 109),(R Z6142 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z559,(R Z4809 u72 72),Z559,Z559⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z6374 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z926,Z4986,Z926,Z926⟩,⟨(R Z1733 u36 36),Z5694,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2750,(R Z6576 u108 108),Z2750,Z2750⟩,⟨Z3856,Z7552,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u72 72),(R Z7689 u92 92),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),(R (R Z5030 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1848 100),Z5742,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2810 u39 39),Z6668,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨Z1175,Z5182,Z1175,Z1175⟩,⟨Z2158,Z6020,Z2158,Z2158⟩,⟨Z2999,(R Z6925 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z483,Z4672,Z483,Z483⟩,⟨Z1362,Z5442,Z1362,Z1362⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6250 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3392,(R (R Z7121 u92 92) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z591 u16 16),(R Z4848 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1529 93),Z5577,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),(R Z6452 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4092 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),Z5072,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨Z2844,Z6742,Z2844,Z2844⟩⟩,⟨⟨Z292,Z4455,Z292,Z292⟩,⟨(R u20 Z1208 20),Z5234,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨Z3051,Z6953,Z3051,Z3051⟩⟩,⟨⟨Z506,(R Z4744 u72 72),Z506,Z506⟩,⟨(R Z1408 u92 92),Z5476,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2398 45),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3462,Z7229,Z3462,Z3462⟩⟩,⟨⟨(R Z694 u16 16),(R Z4888 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R Z6496 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,(R (R Z7463 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5119 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1969,Z5865,Z1969,Z1969⟩,⟨Z2870,(R (R Z6791 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4540,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5263,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2255,(R (R Z6110 u16 16) u80 80),Z2255,Z2255⟩,⟨(R Z3258 u128 128),Z7037,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z544,(R Z4773 u72 72),Z544,Z544⟩,⟨(R u29 Z1474 29),Z5505,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6334 u16 16) u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3566,(R Z7321 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4958 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5672 u39 39) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 Z2665 124),Z6538,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3811,Z7496,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5147,Z1140,Z1140⟩,⟨(R u100 Z2068 100),(R Z5988 u92 92),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2927 113),(R Z6822 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4628 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5299,Z1322,Z1322⟩,⟨(R u109 Z2319 109),Z6156,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7076 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z563,(R Z4817 u72 72),Z563,Z563⟩,⟨(R u93 Z1497 93),Z5553,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7409 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z931 u84 84),Z4993,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1749 100),(R (R Z5717 u39 39) u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2763,Z6588,Z2763,Z2763⟩,⟨Z3873,Z7575,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7705 u92 92) u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z995 20),Z5036,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1856 100),(R (R Z5789 u39 39) u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2820,Z6696,Z2820,Z2820⟩⟩,⟨⟨Z259,(R (R Z4390 u39 39) u103 103),Z259,Z259⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨Z2179,Z6032,Z2179,Z2179⟩,⟨(R u124 Z3028 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4696,Z491,Z491⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R u109 Z2357 109),(R Z6266 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4855 u72 72),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1552 u126 126),Z5589,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2557 113),Z6460,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4117,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5093,Z1042,Z1042⟩,⟨Z1940,(R (R Z5823 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u64 Z2849 64),Z6771,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4483 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1213 20),Z5242,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2215,(R Z6076 u108 108),Z2215,Z2215⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R Z6960 u92 92),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z510,(R Z4754 u72 72),Z510,Z510⟩,⟨Z1414,(R (R Z5483 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2420 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3467,Z7260,Z3467,Z3467⟩⟩,⟨⟨(R Z718 u80 80),Z4906,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5637,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3758,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1116,Z5127,Z1116,Z1116⟩,⟨Z1974,Z5960,Z1974,Z1974⟩,⟨Z2878,(R Z6799 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z357,(R (R Z4591 u39 39) u103 103),Z357,Z357⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6122,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3263,(R (R Z7053 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z548,(R Z4799 u72 72),Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z6349,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3575,(R Z7345 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4967,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5679,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z6548,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3821,(R Z7512 u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4252,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R (R Z6832 u92 92) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4634 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5309,Z1330,Z1330⟩,⟨(R u109 Z2323 109),Z6188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7084 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z568,(R Z4822 u72 72),Z568,Z568⟩,⟨(R u29 Z1501 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R Z6408 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z941 20),Z5001,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1755,Z5724,Z1755,Z1755⟩,⟨Z2773,Z6610,Z2773,Z2773⟩,⟨Z3877,(R Z7582 u92 92),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u72 72),(R Z7749 u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z5053,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5795 u39 39) u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2834 u103 103),(R Z6724 u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z267,Z4418,Z267,Z267⟩,⟨Z1196,Z5218,Z1196,Z1196⟩,⟨(R Z2185 u108 108),Z6046,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z498,Z4720,Z498,Z498⟩,⟨Z1384,Z5457,Z1384,Z1384⟩,⟨(R u109 Z2364 109),Z6284,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3434,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4872 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5601,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6472,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3715,(R (R Z7444 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5101,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z5831 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2853,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z308,Z4519,Z308,Z308⟩,⟨(R u20 Z1218 20),Z5249,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2237 u108 108),Z6084,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6984 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z519,(R Z4761 u72 72),Z519,Z519⟩,⟨Z1419,Z5489,Z1419,Z1419⟩,⟨(R u64 Z2441 64),(R (R Z6320 u16 16) u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3528,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z722,Z4912,Z722,Z722⟩,⟨(R u93 Z1594 93),Z5643,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),(R Z6516 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,(R (R Z7477 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4211,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,Z5133,Z1120,Z1120⟩,⟨Z2044,(R (R Z5970 u16 16) u80 80),Z2044,Z2044⟩,⟨(R Z2887 u128 128),Z6806,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z365,Z4597,Z365,Z365⟩,⟨(R u93 Z1286 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z6132,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3272 64),Z7062,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z555,(R Z4804 u72 72),Z555,Z555⟩,⟨(R u93 Z1489 93),Z5531,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z6358 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4980,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5686 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩,⟨Z3830,(R Z7518 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4327,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1158,(R (R Z5167 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R Z6004 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R Z6856 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z460,(R (R Z4647 u39 39) u103 103),Z460,Z460⟩,⟨Z1350,Z5426,Z1350,Z1350⟩,⟨(R u109 Z2328 109),Z6200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7096 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z575,(R (R (R Z4830 u39 39) u72 72) u103 103),Z575,Z575⟩,⟨(R u29 Z1505 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,(R (R Z7421 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z979,Z5007,Z979,Z979⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z5728 u39 39) u103 103),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R Z2782 u126 126),(R Z6638 u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3883,Z7618,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3992 u72 72),(R Z7667 u108 108),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z5024,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),Z5737,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,Z6656,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4344,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,Z5177,Z1171,Z1171⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u124 Z2988 124),Z6909,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4655,Z475,Z475⟩,⟨(R Z1357 u92 92),Z5436,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7110,Z3373,Z3373⟩⟩,⟨⟨(R Z586 u16 16),(R Z4840 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5572,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,(R (R Z7428 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4048 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),(R (R Z5065 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨Z2841,Z6735,Z2841,Z2841⟩⟩,⟨⟨Z283,Z4450,Z283,Z283⟩,⟨Z1204,Z5229,Z1204,Z1204⟩,⟨Z2197,(R Z6058 u92 92),Z2197,Z2197⟩,⟨Z3041,(R (R Z6944 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z503,(R Z4738 u72 72),Z503,Z503⟩,⟨Z1403,(R (R Z5473 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2386 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,Z7213,Z3456,Z3456⟩⟩,⟨⟨Z671,(R (R (R Z4879 u39 39) u72 72) u103 103),Z671,Z671⟩,⟨(R u29 Z1567 29),Z5621,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z6484,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3729,(R (R Z7457 u16 16) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,Z5110,Z1091,Z1091⟩,⟨Z1964,Z5853,Z1964,Z1964⟩,⟨Z2863,(R (R Z6788 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4527,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1236,Z5259,Z1236,Z1236⟩,⟨Z2243,Z6096,Z2243,Z2243⟩,⟨Z3211,(R Z7009 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z541,(R Z4770 u72 72),Z541,Z541⟩,⟨(R u20 Z1430 20),Z5498,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6328 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3542,(R (R Z7302 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4929 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5657,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u124 Z2659 124),(R Z6528 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3794,Z7491,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4227,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5142,Z1133,Z1133⟩,⟨(R (R Z2053 u36 36) u39 39),Z5982,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R Z2892 u128 128),Z6813,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z4620,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z6146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7072 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z560,(R Z4812 u72 72),Z560,Z560⟩,⟨(R u93 Z1494 93),Z5538,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6378,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R (R Z7405 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z927,Z4987,Z927,Z927⟩,⟨(R Z1734 u36 36),Z5697,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u62 Z2752 62),Z6580,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3861,(R Z7567 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u72 72),(R Z7692 u92 92),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),(R (R Z5031 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1850 100),Z5743,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2815,Z6680,Z2815,Z2815⟩⟩,⟨⟨Z249,Z4356,Z249,Z249⟩,⟨Z1179,Z5183,Z1179,Z1179⟩,⟨Z2159,Z6022,Z2159,Z2159⟩,⟨Z3018,Z6927,Z3018,Z3018⟩⟩,⟨⟨Z486,Z4680,Z486,Z486⟩,⟨Z1368,Z5443,Z1368,Z1368⟩,⟨(R u45 Z2338 45),(R Z6252 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3393,(R Z7122 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z593,(R (R (R Z4851 u39 39) u72 72) u103 103),Z593,Z593⟩,⟨(R u93 Z1531 93),Z5580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z6454,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3679,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1008 20),Z5088,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1928,(R (R Z5818 u39 39) u103 103),Z1928,Z1928⟩,⟨(R u64 Z2845 64),(R (R Z6749 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z293,Z4456,Z293,Z293⟩,⟨Z1209,Z5238,Z1209,Z1209⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,⟨(R u124 Z3080 124),Z6954,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z507,(R Z4745 u72 72),Z507,Z507⟩,⟨(R Z1409 u92 92),Z5477,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2409 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R Z7231 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z695 u16 16),(R Z4894 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R Z6498 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3737,(R (R Z7466 u16 16) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4159 u39 39) u103 103),Z88,Z88⟩,⟨Z1108,Z5122,Z1108,Z1108⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨Z2872,Z6793,Z2872,Z2872⟩⟩,⟨⟨(R Z352 u103 103),Z4551,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5264,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6114,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R Z3259 u128 128),(R (R Z7038 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z545,(R (R (R Z4776 u39 39) u72 72) u103 103),Z545,Z545⟩,⟨(R u29 Z1477 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,(R Z7332 u92 92),Z3570,Z3570⟩⟩,⟨⟨(R Z773 u80 80),Z4960,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5674,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u100 Z2666 100),Z6540,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3813,Z7498,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z5157 u39 39) u103 103),Z1142,Z1142⟩,⟨Z2070,Z5990,Z2070,Z2070⟩,⟨(R u113 Z2928 113),Z6823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4630 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z6162,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R (R Z7077 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z564,(R (R (R Z4818 u39 39) u72 72) u103 103),Z564,Z564⟩,⟨(R u93 Z1498 93),Z5554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z6402,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R (R Z7411 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4994 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1750 100),Z5718,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2764,Z6592,Z2764,Z2764⟩,⟨Z3874,(R Z7578 u92 92),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u72 72),(R Z7707 u92 92),(R u65 Z25 65)⟩,⟨(R u20 Z996 20),Z5037,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1857 100),(R (R Z5790 u39 39) u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2822,Z6715,Z2822,Z2822⟩⟩,⟨⟨Z261,(R (R Z4392 u39 39) u103 103),Z261,Z261⟩,⟨Z1186,(R (R Z5214 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨(R u124 Z3029 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z492,Z4707,Z492,Z492⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R u109 Z2359 109),Z6276,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3422,(R (R Z7188 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4858 u72 72),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6462,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z5824 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2850,(R (R Z6779 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z297 u72 72),Z4491,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1214 20),Z5243,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6976,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z511,(R Z4755 u72 72),Z511,Z511⟩,⟨(R u20 Z1415 20),(R (R Z5484 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2421 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3509,Z7261,Z3509,Z3509⟩⟩,⟨⟨(R Z719 u80 80),Z4907,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3759,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4176,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,Z5129,Z1117,Z1117⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨Z2879,Z6800,Z2879,Z2879⟩⟩,⟨⟨Z359,(R (R Z4592 u39 39) u103 103),Z359,Z359⟩,⟨(R u29 Z1260 29),Z5280,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2297 45),Z6124,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7056,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z550,(R Z4800 u72 72),Z550,Z550⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3577,(R Z7370 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4971 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5681 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),Z6550,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3823,(R (R Z7515 u92 92) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4314,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1148,Z5161,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z6833 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4635 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5420,Z1333,Z1333⟩,⟨(R u109 Z2324 109),(R Z6190 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,(R Z7088 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z569,(R Z4825 u72 72),Z569,Z569⟩,⟨(R u29 Z1502 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R (R Z7417 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z942 20),(R (R Z5004 u39 39) u103 103),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1756,(R (R Z5725 u39 39) u103 103),Z1756,Z1756⟩,⟨Z2776,(R Z6630 u108 108),Z2776,Z2776⟩,⟨Z3878,(R Z7583 u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4031 u72 72),Z7759,(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),Z5058,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5797,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2836 u103 103),Z6726,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z269,Z4420,Z269,Z269⟩,⟨Z1198,Z5221,Z1198,Z1198⟩,⟨(R Z2186 u108 108),Z6050,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z499,(R Z4733 u72 72),Z499,Z499⟩,⟨Z1385,Z5458,Z1385,Z1385⟩,⟨(R Z2381 u126 126),Z6286,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3451,(R (R Z7197 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4875 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z6474,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3716,(R (R Z7448 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R (R Z5834 u39 39) u103 103),Z1949,Z1949⟩,⟨(R u64 Z2855 64),(R (R Z6783 u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4520,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1220 20),(R (R Z5250 u39 39) u103 103),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2238 u108 108),Z6086,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6985 u92 92) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,(R Z4763 u72 72),Z522,Z522⟩,⟨(R u20 Z1421 20),Z5490,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u64 Z2452 64),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3531,(R (R Z7298 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z724,(R (R Z4913 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1595 93),Z5646,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2617 113),(R Z6518 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,(R (R Z7481 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨Z2045,Z5974,Z2045,Z2045⟩,⟨(R Z2888 u128 128),(R Z6807 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z366,Z4603,Z366,Z366⟩,⟨(R u93 Z1287 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6134,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3273 64),(R (R Z7068 u16 16) u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z556,(R (R (R Z4805 u39 39) u72 72) u103 103),Z556,Z556⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6362,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,(R (R Z7401 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4982,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5688,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩,⟨Z3843,(R Z7519 u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z194,Z4334,Z194,Z194⟩,⟨Z1161,(R (R Z5168 u39 39) u103 103),Z1161,Z1161⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),(R Z6863 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z465,(R (R Z4648 u39 39) u103 103),Z465,Z465⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩,⟨⟨Z579,(R Z4831 u72 72),Z579,Z579⟩,⟨(R u29 Z1506 29),Z5566,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z6428,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3645,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z980,Z5008,Z980,Z980⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5731 u39 39) u103 103),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2783,(R Z6640 u108 108),Z2783,Z2783⟩,⟨Z3885,(R Z7633 u92 92),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26657 ok26657)
