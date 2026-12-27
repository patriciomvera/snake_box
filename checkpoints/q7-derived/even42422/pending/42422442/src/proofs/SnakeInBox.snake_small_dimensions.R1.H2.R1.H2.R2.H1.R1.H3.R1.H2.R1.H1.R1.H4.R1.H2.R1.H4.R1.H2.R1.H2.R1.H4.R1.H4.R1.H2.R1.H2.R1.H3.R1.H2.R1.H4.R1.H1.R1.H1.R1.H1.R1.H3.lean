import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 936838889426518052) (lf 57349)) (node (lf 417827) (lf 112163272900684) (lf 417827) (lf 417827)) (node (lf 14027382921) (lf 1008893184392675358) (lf 14027382921) (lf 14027382921)) (node (lf 24160051300) (lf 137997836943368) (lf 24160051300) (lf 24160051300))) (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 17046831230) (lf 3154436111) (lf 3154436111)) (node (lf 1843409) (lf 138552827412566) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 1130512368053829652) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 105562780467235) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189122443157590) (lf 8265006131814288850990) (lf 189122443157590) (lf 189122443157590)) (node (lf 1024123) (lf 1062957274601717828) (lf 1024123) (lf 1024123))) (node (node (lf 10671546503) (lf 13087637548) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 9298113862040845713436) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 9371864829330008408128) (lf 17248821469) (lf 17248821469)) (node (lf 3227913) (lf 140753863925876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3293515) (lf 9076861034940148318264) (lf 1204359)) (node (lf 1026919682631049378) (lf 139651063988302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1053954476615417994) (lf 11543363628) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484331) (lf 1130485979237498892) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731907717) (lf 3309935) (lf 9731907717) (lf 9731907717)) (node (lf 167130062766124) (lf 954858788178526254) (lf 167130062766124) (lf 167130062766124)) (node (lf 1744981) (lf 810742496161595436) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 936833944711200790) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026940559) (lf 138549405024380) (lf 14026940559) (lf 14026940559)) (node (lf 12416639157) (lf 7822194192156302082076) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 819754093462863924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1071965573368102982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1515669) (lf 15033720928) (lf 1515669) (lf 1515669)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1144026463994495052) (lf 1925351) (lf 1925351)) (node (lf 3211543) (lf 738668410120208398) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 774704907478728732) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 12080234548) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130533258238197772) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864371) (lf 1144014370574942262) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 9298023798844391161900) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162423) (lf 1071946881670430756) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 46731190509573) (lf 918841536836894748) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 8265096207105371308084) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 1130538760359821392) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 7084333437505344225310) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9371909876321398472788) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 918821195066474526) (lf 7315234853) (lf 7315234853)) (node (lf 61028197556239) (lf 13690847308) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696983726) (lf 1130512367651176462) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 86871082819614) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 1144052853481914492) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 9371909854331165917228) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421687) (lf 1107976778201088038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822230220957683957892) (lf 819741998096760862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 7896071240443822080028) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 9298077847537477845046) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 138004682096744) (lf 3227907) (lf 3227907))) (node (node (lf 10671595665) (lf 1135006070465912884) (lf 10671595665) (lf 10671595665)) (node (lf 117111747289221) (lf 9297978755151535980574) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1130484879457419272) (lf 7449927719) (lf 7449927719)) (node (lf 3277107) (lf 7305739405685070168100) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 1153035864822644772) (lf 548871)) (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 114362498449544) (lf 8265096195010743402526) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449960491) (lf 1130534357481406472) (lf 7449960491) (lf 7449960491))) (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 864785696119324716) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 137998642249748) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96217938911367) (lf 112159850332227) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 10469621788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 7822338317239982850094) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1130537660042870852) (lf 2072827) (lf 2072827))) (node (node (lf 14429642887) (lf 12080144436) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1135012667535769664) (lf 942181) (lf 942181)) (node (lf 3358987) (lf 738667311682322444) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1071964470836396100) (lf 1335435)) (node (lf 1368103) (lf 1135023662652096579) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 139649520484396) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 828747552983023628) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 3557187603) (lf 819754097892048948) (lf 3557187603) (lf 3557187603)) (node (lf 64327135158293) (lf 9371756731943835041836) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 137998776467478) (lf 16443547861) (lf 16443547861))) (node (node (lf 936828446616682632) (lf 139651064135806) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515703) (lf 9371720694350722990108) (lf 1515703) (lf 1515703)) (node (lf 8389402717) (lf 7527136372163099492404) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 140750776918086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 6420241643651337650206) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 9371900864724097204300) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 8781713106670514438158) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 864776900026302492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 139650057355316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291503) (lf 1130537656284774412) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 1135012668878323776) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 9298077842039919706156) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 1130512369261789222) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12147925139) (lf 963856087936163868) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 9297969746852769595420) (lf 2056381) (lf 2056381)) (node (lf 9298167940976408625308) (lf 9298122882434240004148) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105597) (lf 129752774836312) (lf 2105597) (lf 2105597))) (node (node (lf 8117414155484147122316) (lf 918841538044854318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 7895990176750040891422) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 9298167937122211463254) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 738672809240461334) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 1144001176435408926) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 138552156323916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248919761) (lf 85221681463310) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046280383705464964) (lf 1179715) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 7084369475098456277038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 101165472481336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832446984211) (lf 918821190502735902) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389140541) (lf 918820091125661724) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 1008906378532208694) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 17181139048) (lf 3318163) (lf 3318163))) (node (node (lf 1843359) (lf 918839882200670272) (lf 1843359) (lf 1843359)) (node (lf 47834057990151) (lf 7822284265248361283614) (lf 47834057990151) (lf 47834057990151)) (node (lf 108203214782563847118569510) (lf 747682759421771784) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178809) (lf 7674728330355460833316) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 1071946878650482724) (lf 548883)) (node (lf 10773132750418740527108) (lf 1135019264605519939) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302231115) (lf 9298122870339612098590) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 145136138895364) (lf 3309929) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384938639) (lf 963864887921655852) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 783720898397323308) (lf 7718232147) (lf 7718232147)) (node (lf 64328208916533) (lf 1130537656821645332) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 783713206245908618) (lf 13087408206) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 138548935098396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 7896161322331974303790) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 140754334285892) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 94568603549726) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 9298113881832055013440) (lf 843843) (lf 843843)) (node (lf 3293453) (lf 9076861010750892507148) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3539279) (lf 140750776631366) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1135024762163740739) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468997) (lf 112161863598126) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484301) (lf 1130512367516958732) (lf 16980484301) (lf 16980484301))) (node (node (lf 80396297311661228071944203) (lf 3162487) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 954862086713409588) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 8264961094718503436332) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 747687708499165220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (node (lf 1581241) (lf 7527055294175667142684) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 8265006135112823734324) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 138002668781648) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 878297596391964716) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 7527046288075924013086) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1008922871206674510) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 6789140490831622602772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 1134992877669023772) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139655) (lf 123157516910646) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503584176538181550126) (lf 140746884603916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025196665124454420) (lf 1135019265948090444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254355) (lf 1008900880974069804) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 137999850078246) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147990677) (lf 1144000075715338268) (lf 12147990677) (lf 12147990677)) (node (lf 2056383) (lf 7822239228152575868956) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 7527136373262611120182) (lf 8523620447) (lf 8523620447)) (node (lf 17249050817) (lf 134148673929304) (lf 17249050817) (lf 17249050817))) (node (node (lf 10551960965571011592206) (lf 1135002771930857507) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940561512599404548) (lf 810734799580200990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 137998775836694) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 12214992950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 15033172046) (lf 1712209) (lf 1712209)) (node (lf 140753462198480) (lf 1071941932995690510) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1171471) (lf 95668451541038) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 711654508266242076) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 7896026214343152943150) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248985273) (lf 891820488761327684) (lf 17248985273) (lf 17248985273))) (node (node (lf 10256777031044682629126) (lf 963857187447791646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 9298122883533751631926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424517) (lf 1130534364192292972) (lf 3424517) (lf 3424517))) (node (node (lf 1843357) (lf 963875879145463872) (lf 1843357) (lf 1843357)) (node (lf 12027736546106338197510) (lf 9371810767442782191646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1130511267736879112) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 891802892078989348) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 9076861025044543668262) (lf 1204357)) (node (lf 99517413499013) (lf 117653516173379) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214667) (lf 95669054717996) (lf 5302214667) (lf 5302214667)) (node (lf 68726792429645) (lf 698136016963354636) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731907719) (lf 3244397) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 819750799357165614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 9297942734051098345516) (lf 16309199059) (lf 16309199059)) (node (lf 16980549875) (lf 747682760361295894) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956877) (lf 117660831580246) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937331252) (lf 6715389547731715719196) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056403) (lf 8265105211006091182126) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 108862053875782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237129) (lf 14227767331) (lf 1237129) (lf 1237129)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 548899) (lf 9371909865326282195008) (lf 548899) (lf 548899)) (node (lf 3326223) (lf 6789140487533087719438) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 1108015258624950360) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1144052852273938467) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114947084) (lf 123156980039726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 137998105247756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 918834389206007862) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 864785691690139692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975260759) (lf 90168208588836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220629) (lf 864776894657355804) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 8264925057125391384604) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 8265060178308352278580) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 1130534362313244752) (lf 17249067261) (lf 17249067261))) (node (node (lf 1286173) (lf 94568939372588) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8264916051025648255006) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1144031961552699470) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 738671709728833556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3293529) (lf 13221666949) (lf 13221666949)) (node (lf 3020251149) (lf 783713206245113886) (lf 3020251149) (lf 3020251149)) (node (lf 44535523106831) (lf 117660629778496) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 747682759824424974) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 138548129792078) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 9298113870836938735660) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1130533259983028262) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295670933) (lf 878296495940796446) (lf 14295670933) (lf 14295670933)) (node (lf 1400987) (lf 9371765730346996776988) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 9298023804341949300790) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 17181925464) (lf 3162371) (lf 3162371))) (node (node (lf 10671546511) (lf 954862082686615587) (lf 10671546511) (lf 10671546511)) (node (lf 13758931077) (lf 7527091324072197799966) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 1130480481410842632) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 747687705076613156) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 14228258900) (lf 1433647) (lf 1433647)) (node (lf 1712333) (lf 123159530176596) (lf 1712333) (lf 1712333)) (node (lf 7852679219) (lf 1130485979774369812) (lf 7852679219) (lf 7852679219))) (node (node (lf 43432789794823) (lf 107214464483380) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424767508503) (lf 9297870667660967264284) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 7527136368864564609070) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16510779576) (lf 107762542116932) (lf 16510779576) (lf 16510779576))) (node (node (lf 84023517546408279781031942) (lf 1144003926154002462) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1008892084881047580) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 7822338327135587500096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 140753327317100) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880251736208) (lf 1135012667535679552) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15503777927) (lf 9298077834343338311710) (lf 15503777927) (lf 15503777927)) (node (lf 197919140266084) (lf 1130517864806744072) (lf 197919140266084) (lf 197919140266084)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 8781587017975575740452) (lf 286725)) (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 14027366537) (lf 1134993975838097438) (lf 14027366537) (lf 14027366537)) (node (lf 7449976939) (lf 1062934733338279944) (lf 7449976939) (lf 7449976939))) (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 783720902826508332) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 139652339056726) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 1130517865612050452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387271) (lf 105564056191040) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 9298023799943902789678) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 1130533261996294212) (lf 1040507) (lf 1040507))) (node (node (lf 12282224791) (lf 11678277678) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 9371900838335818137628) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 954868679756595264) (lf 17248821457) (lf 17248821457)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3342667) (lf 891820484265033796) (lf 1335431)) (node (lf 1026915284114751620) (lf 963886874261880899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 116559775957036) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 738675560435449868) (lf 15906726093) (lf 15906726093))) (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (node (lf 20401471532) (lf 963865987433283630) (lf 20401471532) (lf 20401471532)) (node (lf 48933972369477) (lf 7822230229749414133804) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549861) (lf 1130517865746268182) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 138548129792067) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 7822239241346715402292) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1130534361642156102) (lf 2089087) (lf 2089087))) (node (node (lf 12416360585) (lf 15033172035) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 123155906297886) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 7896161338824648720460) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 738668411193950222) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 783712106733486108) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 116560312827956) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 1071941932861472780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412501) (lf 918839886764146752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 9371810775139363586092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 882796796832153638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 85767142006812) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 810733700068573212) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 9298113875234985246772) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 140751448268880) (lf 17249067201) (lf 17249067201))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 7527055295275178770462) (lf 1663171) (lf 1663171)) (node (lf 107598678076773038304034852) (lf 9298167936022699835476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 86871082909726) (lf 7315234829) (lf 7315234829)) (node (lf 52232104501263) (lf 116561923440716) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248936173) (lf 936833944174329870) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552966797) (lf 107212988088350) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 86871887822876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9371954890327439704108) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 140754334040102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237015) (lf 878301993499017246) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 8265006121918684200988) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 9371864823832450269238) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 134150821412968) (lf 3260675) (lf 3260675))) (node (node (lf 12953313437) (lf 954863182198366262) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172895966150788) (lf 9371765731446508404766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 698140414741495816) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 90166933520420) (lf 155659)) (node (lf 1351717) (lf 1008918477656555596) (lf 1351717) (lf 1351717)) (node (lf 13289160840) (lf 9298113863140357341214) (lf 13289160840) (lf 13289160840)) (node (lf 16040960235) (lf 1098963530357309448) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 918828891647868972) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 6715398563727063498796) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300565) (lf 1062934734143586324) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6420178585566483398790) (lf 112163273441356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 9298077843139431333934) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1130538759554515012) (lf 2089211) (lf 2089211))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 9298167905236374257692) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1144019866924728384) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 1153022669072302092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3359055) (lf 140750642413636) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1135023667417153620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162629) (lf 98967723868206) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 1130504670935449612) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 3228021) (lf 5033271307) (lf 5033271307)) (node (lf 7717953587) (lf 864790094165835828) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 7084369473998944649260) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547829) (lf 1062934734277804054) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 6641611578635998052380) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 864790089736650804) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 140754334302278) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237595) (lf 17046986878) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 6641602572536254922782) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 8265105227498765598796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 9076861011850404134926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 918820095554846748) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 105565330604086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 1107970729880502284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 1144019868133081152) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 9371864818334892130348) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086115580952630) (lf 936839992360697894) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14295408787) (lf 1008892084880957468) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 7084369465202851627036) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 9298167918430513791028) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 138004547862616) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302559) (lf 107214061289518) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 9297942726354516951070) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 9371954913417183887446) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 936831191771381782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884109) (lf 11543904300) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 139651667968076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753462198480) (lf 137998239596558) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7527046286980976582794) (lf 1597584) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857884217955877012) (lf 6715326497336932417564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 7527091332868290822190) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001717) (lf 138001058168888) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371463) (lf 918821190502998046) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 7822338307344378200092) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 8265096208204882935862) (lf 17114587295) (lf 17114587295)) (node (lf 3326211) (lf 17180876904) (lf 3326211) (lf 3326211))) (node (node (lf 15100797073) (lf 105558351306816) (lf 15100797073) (lf 15100797073)) (node (lf 56630151012359) (lf 7896071241543333707806) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577847527) (lf 1130494775062216712) (lf 16577847527) (lf 16577847527)) (node (lf 3211577) (lf 882795693897973796) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 1107975676206317604) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1144026463994478659) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181279307) (lf 9371909846634584522782) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 140747891343368) (lf 1941613) (lf 1941613))) (node (node (lf 145136138895364) (lf 3342697) (lf 145136138895364) (lf 145136138895364)) (node (lf 855780147877691534) (lf 1135001673762045996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151123) (lf 7822203208151649861676) (lf 5839151123) (lf 5839151123)) (node (lf 13724936101522781798484) (lf 1130538756333289492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 783713206245908614) (lf 116557896908867) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 139648446742556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 8265096203806836424750) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 936857584546742342) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026205551422750854) (lf 13691543628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 95668115193886) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 9371900858127027437632) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 6051198666989325418510) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3178833) (lf 9076861042636729712710) (lf 872488965)) (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 11677581358) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 936833944040112140) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 3211639) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1135006071808557108) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 9297978762848117375020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 882795697320525860) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570224147) (lf 13087506460) (lf 5570224147) (lf 5570224147)) (node (lf 516157) (lf 783712102304301084) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 9298023803242437673012) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1062963871671484496) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 864785690750451747) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 774706002561171486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1135023662652096590) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7231862348601457147924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 1144000076923781148) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806795) (lf 112163071557696) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114718443) (lf 698140415144149006) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 1144026465202847820) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 1135001672419491884) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 91269867831334) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295474325) (lf 10940039198) (lf 14295474325) (lf 14295474325)) (node (lf 1466539) (lf 7896026204447548293148) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 864791189248278582) (lf 6510338079) (lf 6510338079)) (node (lf 141304224555201) (lf 138005084799064) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910645915652) (lf 8264952079822667284510) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 16845045787) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 7305658340891777351716) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1062952877763674252) (lf 12886081600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 16912449614) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181819088) (lf 1130534357884059662) (lf 17181819088) (lf 17181819088))) (node (node (lf 25840603750411) (lf 95667175841838) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508531) (lf 7822131141761518780444) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 8264961095818015064110) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181884660) (lf 1130512371275055172) (lf 17181884660) (lf 17181884660))) (node (node (lf 10256777044239291965458) (lf 963877533244899358) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107757) (lf 9371864809538799108124) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 9371954895824997842998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 1099008061853302892) (lf 3449251) (lf 3449251))) (node (node (lf 1581201) (lf 1008911876090257472) (lf 1581201) (lf 1581201)) (node (lf 12027736550504384708614) (lf 918821190637289502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 891797947497889800) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 891802893152731172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 936849883469054008) (lf 1335429)) (node (lf 125906229502117) (lf 117660831105102) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 98967589650476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792429613) (lf 698139315498287116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 864786795630952494) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 9371729710346070769708) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 1130494776001740822) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 123156242235488) (lf 114908697059469) (lf 114908697059469)) (node (lf 171527639580724) (lf 7084324429206577840156) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728667) (lf 9298122879135705120814) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 138001997692998) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1515671) (lf 14227767363) (lf 1515671) (lf 1515671)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 7231862345302922264590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 1108015258624950376) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1144052852273938499) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 138550143057966) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 85221547245580) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 100065222443062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 7822284272944942678060) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260727) (lf 90170356203556) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139004465171) (lf 864780749122306076) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 9297942725255005323292) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 9298077846437966217268) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 1098992668690514000) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 33537050976269) (lf 107213927071788) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 9297933719155262193694) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1135030259721961550) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 9076536755975767752724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 7315234859) (lf 810734804009386014) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806735) (lf 123158187999296) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718383) (lf 1130494775464869902) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 139647641436238) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 9371900847131911159852) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 1071947981182058534) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 783713199668355102) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 7527136358968959959068) (lf 2056363) (lf 2056363)) (node (lf 8523604047) (lf 9371810780636921724982) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 129752774836328) (lf 3187075) (lf 3187075))) (node (node (lf 12819095695) (lf 954862082686738484) (lf 12819095695) (lf 12819095695)) (node (lf 15369674949) (lf 819741998834958366) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 698136016694919176) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 8781397866791225835556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 14362476630) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 138552693194836) (lf 14027432081) (lf 14027432081)) (node (lf 7986896979) (lf 1130494775867523092) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863667727) (lf 100066498052150) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 9371657643955939688476) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 864786791201767470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181884600) (lf 138001863344196) (lf 17181884600) (lf 17181884600))) (node (node (lf 10671546515) (lf 1144001175226966046) (lf 10671546515) (lf 10671546515)) (node (lf 16980123837) (lf 1134992876326469660) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 7896125303430559924288) (lf 15101321425) (lf 15101321425)) (node (lf 3408135) (lf 140754334613612) (lf 3408135) (lf 3408135))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 9371864810638310735902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 197919140266084) (lf 85221278679048) (lf 197919140266084) (lf 197919140266084)) (node (lf 3375425) (lf 9076689887159191650340) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 9002947946860493013028) (lf 548869)) (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 13960265924) (lf 1144001175227056158) (lf 13960265924) (lf 13960265924)) (node (lf 7315742795) (lf 1130533257969762312) (lf 7315742795) (lf 7315742795))) (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 810742500590780460) (lf 7449468943) (lf 7449468943)) (node (lf 1712273) (lf 138553498501216) (lf 1712273) (lf 1712273)) (node (lf 2007157) (lf 137998642118676) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 105562780491840) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 9371810776238875213870) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 1071964473856475204) (lf 1007731) (lf 1007731))) (node (node (lf 14429708439) (lf 12080021539) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 8265105201110486532124) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 963875879145553984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293449) (lf 9076861008551869251592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1153030369411907652) (lf 1597575)) (node (lf 1026919682161262724) (lf 963886881576763476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 123156845821996) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726061) (lf 747682759690207244) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 20401618988) (lf 1135002773273673774) (lf 20401618988) (lf 20401618988)) (node (lf 64327403610195) (lf 8264952087519248678956) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549845) (lf 137998776336406) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026940557) (lf 138551552508028) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 8264961099116549947444) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 1130537660177088582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1515657) (lf 16912769148) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 138549069316126) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 8265096220299510841420) (lf 1892547) (lf 1892547)) (node (lf 3293463) (lf 8781388847497343172622) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 3020251147) (lf 810733704497758236) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 1130534357749841932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 105562780581952) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 918828887218683948) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390070) (lf 1130511269750145062) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10182981059645083369476) (lf 954848888547205148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 7822230220953321111580) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 9371900851529957670964) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 10402725976) (lf 17249067233) (lf 17249067233))) (node (node (lf 10537312397) (lf 864786790463569966) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 783713201815928862) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9371954912317672259668) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 954849992085504030) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 117661435084876) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960209) (lf 85221681332238) (lf 16040960209) (lf 16040960209))) (node (node (lf 6346382602072256233604) (lf 1179683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9372080991117006307372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323383) (lf 1130511270958104632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327059) (lf 864780749256523806) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 954863182198456374) (lf 15101321375) (lf 15101321375)) (node (lf 3285391) (lf 138005084799080) (lf 3285391) (lf 3285391))) (node (node (lf 1302673) (lf 963870381587324982) (lf 1302673) (lf 1302673)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130485978969063432) (lf 7986798631) (lf 7986798631)) (node (lf 3522869) (lf 828752497295687716) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 1071946878650351652) (lf 548875)) (node (lf 29140078338053) (lf 1008918473160097859) (lf 29140078338053) (lf 29140078338053)) (node (lf 13960265864) (lf 9371900839435329765406) (lf 13960265864) (lf 13960265864)) (node (lf 15906726091) (lf 1130537656016338952) (lf 15906726091) (lf 15906726091))) (node (node (lf 145136138895364) (lf 3228009) (lf 145136138895364) (lf 145136138895364)) (node (lf 34637770711055) (lf 94567664304172) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718215763) (lf 7084333445201925619756) (lf 7718215763) (lf 7718215763)) (node (lf 68727329300533) (lf 1130533258775068692) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 711647915559436422) (lf 9664315427) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 117658213859356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 954858784151945262) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 140750642962500) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 12885426211) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 9371954881531346681884) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 7896161332227578953792) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 936825694213242892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3408207) (lf 9076861041537218084932) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1144030862041055299) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388872717) (lf 100067235512366) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 882790748511567884) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 3691405331) (lf 918833289694380084) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 819749695416352812) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 1071941933532561430) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 6715398554930970476572) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 7822284277342989189172) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 138002668650576) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 17046683715) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 6715389548831227346974) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 6051207677487115059220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 85771571281948) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503516619794991923246) (lf 1130538755796418572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 112159850348620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 954857684640317484) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 1130517866820010022) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 9371954894725486215220) (lf 6510338135) (lf 6510338135)) (node (lf 17249050817) (lf 130852286480472) (lf 17249050817) (lf 17249050817))) (node (node (lf 34636696838159) (lf 954858784151855150) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940565911115702338) (lf 9371729702649489375262) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547813) (lf 9372081014206750490710) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 9076861016248450646038) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 11678122030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929432590) (lf 14227767374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181819116) (lf 1062934733740933134) (lf 17181819116) (lf 17181819116))) (node (node (lf 7527046286980775231620) (lf 94567664214060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 7084261378811794538524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 819750794927980590) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896633) (lf 1062950677531951160) (lf 16577896633) (lf 16577896633))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 7896125283639350624284) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 9298113876334496874550) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391749) (lf 17181925480) (lf 3391749) (lf 3391749))) (node (node (lf 1286289) (lf 954868679756480547) (lf 1286289) (lf 1286289)) (node (lf 12027736550504854511682) (lf 8265006123018195828766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1130504670667014152) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 9076680879959936892964) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 140748495061028) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1144026468625399884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5167996939) (lf 9371954882630858309662) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478797) (lf 140746616168456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 17716813830) (lf 3178861) (lf 17716813830) (lf 17716813830)) (node (lf 1071961176664260774) (lf 1144008873016803372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 7895990184446622285868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798452) (lf 140747891441684) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 783713206178758790) (lf 116561319952468) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 9298113871936450363438) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 1130517868967493702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237141) (lf 1335374) (lf 1237141) (lf 1237141)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 876611) (lf 8265105220901695832128) (lf 876611) (lf 876611)) (node (lf 3211535) (lf 6051207674188580175886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 9076861048134287851600) (lf 1409359877)) (node (lf 127005875364007) (lf 1135030259721961539) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 116559910174766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 1130517865075179532) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 3228023) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 1144013271063314484) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 9371765739143089799212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 891802896575283236) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 7822203199355556839452) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 9371810779537410097204) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 1130533262801600592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 7822194193255813709854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1008923970718318670) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7305649324896429572116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 10604380190) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 12885540928) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943791) (lf 1130485979371716622) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 116557896908878) (lf 134702322573477) (lf 134702322573477)) (node (lf 52232775721031) (lf 1144008871808450604) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 137999850209318) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925125) (lf 10603749406) (lf 12147925125) (lf 12147925125)) (node (lf 1466523) (lf 8264961085922410414108) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 7822284278442500816950) (lf 6376054863) (lf 6376054863)) (node (lf 2105569) (lf 138005219033176) (lf 2105569) (lf 2105569))) (node (node (lf 10551960982613777399822) (lf 1135002771931029550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295867589) (lf 9297969747952281223198) (lf 14295867589) (lf 14295867589)) (node (lf 7449944167) (lf 129752774959212) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 7674593222366639472676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 13691387980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184723389923404) (lf 17046683726) (lf 184723389923404) (lf 184723389923404)) (node (lf 17181802704) (lf 1130538755930636302) (lf 17181802704) (lf 17181802704))) (node (node (lf 43432789794827) (lf 107214061830190) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772698647) (lf 7895918118056491204636) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 9297978763947629002798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 936856485035114564) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10256777044238822162438) (lf 1134993975838007326) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 954848888547295260) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 9372080996614564446262) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 1130537662727225452) (lf 3482023) (lf 3482023))) (node (node (lf 1843345) (lf 1135012667535654947) (lf 1843345) (lf 1843345)) (node (lf 15503909063) (lf 7822338308443889827870) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 8707755005684329529380) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 101162049798200) (lf 1597573)) (node (lf 125905692565637) (lf 138546787237923) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 100067101294636) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1130484879725854732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 918829991159496750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 1130511268676403222) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956873) (lf 123154966773827) (lf 9731956873) (lf 9731956873)) (node (lf 171528109367348) (lf 7527046286976412385308) (lf 171528109367348) (lf 171528109367348)) (node (lf 2056395) (lf 9371909855430677545006) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 1062958374113345606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416376969) (lf 14362001443) (lf 12416376969) (lf 12416376969)) (node (lf 8523341855) (lf 10603839518) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9371954901322555981888) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7305649321597894688782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 9076870070726705397868) (lf 2483134469)) (node (lf 1035927981061849222) (lf 711654512695427100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 139649654702126) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 137998105378828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740957888523) (lf 3342711) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 954863186225037366) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 7896071249239915102252) (lf 134705007206597) (lf 134705007206597)) (node (lf 65428660084791) (lf 1062939682415673380) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46731190509587) (lf 864776894858919964) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 9371729701549977747484) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 954862082686828596) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002305) (lf 1130537660848177232) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 51129237020685) (lf 954857684640038947) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 9371720695450234617886) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1144037459110920270) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 140747421188116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 819742003264143390) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 138551351017536) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 882790748645785614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 85771571191836) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996881045) (lf 1135023663994601556) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 8265105209906579554348) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 783713201077731358) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 864776895597117468) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 7822338321638029361206) (lf 6375989279) (lf 6375989279)) (node (lf 3195139) (lf 138004547862632) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 963869282075697204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 7822239229252087496734) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 1130481580922486792) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 1153012775078117412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 10134610055) (lf 10134610055)) (node (lf 3154468879) (lf 15033565280) (lf 3154468879) (lf 3154468879)) (node (lf 15101206733) (lf 139652204838996) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1130504671472320532) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448981879698046982) (lf 100065222352950) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 94568469331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 7822284274044454305838) (lf 53332287348821) (lf 53332287348821)) (node (lf 17181868216) (lf 107762542248004) (lf 17181868216) (lf 17181868216))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 1144000075715428380) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 8265060184905422045248) (lf 17248821471) (lf 17248821471)) (node (lf 3178761) (lf 1130537662861443182) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 14027382981) (lf 954849988058923038) (lf 14027382981) (lf 14027382981)) (node (lf 197919140266084) (lf 137997836812296) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408193) (lf 1153030367264423972) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 9076734923155465437220) (lf 155655)) (node (lf 1400995) (lf 963882476215304259) (lf 1400995) (lf 1400995)) (node (lf 114362498449544) (lf 7896161313535881281566) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449960523) (lf 1071941932593037320) (lf 7449960523) (lf 7449960523))) (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 819749699845537836) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 139653010145376) (lf 15101206673) (lf 15101206673)) (node (lf 68727329415253) (lf 85222084116500) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96217938911371) (lf 107215269789760) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 112160655638556) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 918829986730311726) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 1130534361507938372) (lf 1007723) (lf 1007723))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1008911876090347584) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1153035866970128452) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 138550008840236) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 1130494775330652172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1144009972528431150) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 9297969755648862617644) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 85222218334230) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940553) (lf 139647641436227) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 9297933718055750565916) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 9297978767246163886132) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 1107994368239648838) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165137297544) (lf 16912449603) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 139648580960286) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 9298113888429124780108) (lf 1892515) (lf 1892515)) (node (lf 3326231) (lf 9076536752677232869390) (lf 3326231) (lf 3326231)))) (node (node (node (lf 78582687194285503361908741) (lf 3473749) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7181017131) (lf 819740903752515612) (lf 7181017131) (lf 7181017131)) (node (lf 8117504253868195217548) (lf 138550545711156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291535) (lf 1098963530625744908) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 954868683783176256) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 7822338316140471222316) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386258998) (lf 891803996086911014) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10537312403) (lf 954870333855924252) (lf 10537312403) (lf 10537312403)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 8265105214304626065460) (lf 16980353181) (lf 16980353181)) (node (lf 17249067201) (lf 16845176920) (lf 17249067201) (lf 17249067201))) (node (node (lf 121506572181645) (lf 918829992434565166) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 7822203200455068467230) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9372081013107238862932) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 7674584207470803320854) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 1134993977180651550) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 123158993305676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936145) (lf 137998239465486) (lf 17248936145) (lf 17248936145))) (node (node (lf 7526974222789667537028) (lf 1335440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 8264952088618760306734) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310192311) (lf 1130517868027969592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371475) (lf 864777994370547742) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575901) (lf 9371810766343270563868) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 963870381587415094) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 135250333057128) (lf 3293443) (lf 3293443))) (node (node (lf 1581215) (lf 1135007169977540662) (lf 1581215) (lf 1581215)) (node (lf 56630687948871) (lf 864777995108745246) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 738675560167014408) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 828752498369429540) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 140748494929956) (lf 286739)) (node (lf 55528894341157) (lf 1008918479804039244) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960249480) (lf 8265105202209998159902) (lf 13960249480) (lf 13960249480)) (node (lf 16040943819) (lf 1107970729612066824) (lf 16040943819) (lf 16040943819))) (node (node (lf 145136138895364) (lf 3260777) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049777679) (lf 954857688666898476) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 7527055302971760164908) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 1130534358286712852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783705509597364358) (lf 9664315459) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 123155772080156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1135002771931119662) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 140750642700356) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 12886237248) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 9372080982320913285148) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 8265096213702441074752) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 140746884317196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 936857580050448454) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1008923970718318659) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162573) (lf 105564793733166) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 891797947766325260) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033287691) (lf 3342709) (lf 5033287691) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 98965710815284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 7822239236948668891180) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 1130537656955863062) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 1515701) (lf 7084333436405832597532) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 7896071253637961613364) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 114359612014672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 221195) (lf 783720904101576748) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 7084324430306089467934) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 9372081008709192351820) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 6125057704176870785044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 954848892573876252) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 12214452278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538449985582) (lf 140747891376140) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 954875280852942924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 963864884029276204) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 91269867700262) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 1564827) (lf 819740899323330588) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 9372080995515052818484) (lf 6510338127) (lf 6510338127)) (node (lf 17249050849) (lf 138004682096728) (lf 17249050849) (lf 17249050849))) (node (node (lf 52228882882575) (lf 1008901984982138926) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953868503918561476612) (lf 7527082316872943042590) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369543845) (lf 9372081019704308629600) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 12080775220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644899552838074382) (lf 14362001486) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973843152) (lf 1130533258372415502) (lf 15973843152) (lf 15973843152))) (node (node (lf 7527046286980976582788) (lf 107213927612460) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 7526983236581629083676) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 7822239238048180518958) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 1130533261190987832) (lf 17249001657) (lf 17249001657))) (node (node (lf 10256632915856606773254) (lf 954870333990141982) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 8265060165114212745244) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9371900852629469298742) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 1071986464089030764) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 954868679756505152) (lf 1581213) (lf 1581213)) (node (lf 12027664488512300269574) (lf 9298023791147809767454) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 882790748243132424) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 7674737337554715590692) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1153055656032239652) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 116553870327875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7181295691) (lf 9372080983420424912926) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478765) (lf 140754333794312) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17716813828) (lf 3195245) (lf 17716813828) (lf 17716813828)) (node (lf 1071952929991475342) (lf 810743600102408238) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 8264925065921484406828) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 140754333892628) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724190736521) (lf 117657408553027) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 6641602571436743295004) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 9371900848231422787630) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 138001997561926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659209) (lf 1597518) (lf 10134659209) (lf 10134659209)) (node (lf 8523341879) (lf 100066161770526) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 9298122889031309770816) (lf 942147) (lf 942147)) (node (lf 3244303) (lf 6125057700878335901710) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 17180721240) (lf 2483101701)) (node (lf 819750800901554310) (lf 1144037459110920259) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344237589254090412032012) (lf 117659421818926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 85221547114508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 864791193677463606) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 7527136367765052981292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1130512369127571492) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 783712101566103580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 7895990175650529263644) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 7822338320538517733428) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 1071971070926241872) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1135024762163740750) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 7674584206371291693076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 774706006990356510) (lf 3020251173) (lf 3020251173)) (node (lf 61028331806791) (lf 116561118134336) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718439) (lf 738675560569667598) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573461) (lf 117657408553038) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 8265096202707324796972) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783927) (lf 1062940781927301158) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408773) (lf 774708756708950046) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 9297978754052024352796) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 8265006136212335362102) (lf 8523604055) (lf 8523604055)) (node (lf 2105537) (lf 17180876888) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572064459407374) (lf 864790088998453300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369609413) (lf 9371756724247253647390) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 698134917183275016) (lf 7986815079) (lf 7986815079)) (node (lf 3178801) (lf 747687704002871332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 1179726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 117661971955796) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 140747891392526) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750407) (lf 98965710725172) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508519) (lf 8264852999531353325596) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 9371765740242601426990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134904) (lf 1130517868833275972) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10256777044239291965446) (lf 1135014319085289502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 963856087936253980) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 918839882334961728) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1108015261108060268) (lf 3514795) (lf 3514795))) (node (node (lf 1843393) (lf 1135012670153392192) (lf 1843393) (lf 1843393)) (node (lf 14430036103) (lf 8265060166213724373022) (lf 14430036103) (lf 14430036103)) (node (lf 197919140266084) (lf 936833943771676680) (lf 197919140266084) (lf 197919140266084)) (node (lf 3522875) (lf 8781541981979301953572) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 140749837107256) (lf 1138823)) (node (lf 810742502000967812) (lf 138546787237955) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 698140415009931276) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (node (lf 4362461229) (lf 95667175931950) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 7527082324569524437036) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1130512368188047382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697059465) (lf 123158389719136) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288719541) (lf 774704903049543708) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 9372080992216517935150) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 1130533262130511942) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220745) (lf 14362894422) (lf 1220745) (lf 1220745)) (node (lf 12953575607) (lf 116558836432926) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9372081002112122585152) (lf 1876163) (lf 1876163)) (node (lf 3162391) (lf 7674584203072756809742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 10470162460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 112162266251316) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1062934733606715404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579221) (lf 1135007171320184886) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 8265006130714777223212) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162455) (lf 1062939680268189732) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004465157) (lf 918820090991370268) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 7084360458003596869660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1008905279020580916) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 1107999867945271376) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020038606868) (lf 963864884029186092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8265105231896812109908) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9076861015148939018260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 864777999537930270) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 139650862661696) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452463) (lf 891797947900542990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 107212853870620) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460757) (lf 1144030863249358932) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 9298122878036193493036) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421719) (lf 1130537658029604902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 8265060179407863906358) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 130852286480488) (lf 3219847) (lf 3219847))) (node (node (lf 1302685) (lf 1008905279020367907) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 8264961087021922041886) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 698139315229851656) (lf 7449927751) (lf 7449927751)) (node (lf 3195187) (lf 7231952429390097743908) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 16912613500) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 123159664394326) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 1130511268542185492) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105863866925062) (lf 107214598701110) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 95667980976156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 189121973370964) (lf 7896071250339426730030) (lf 189121973370964) (lf 189121973370964)) (node (lf 2056315) (lf 138001863475268) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 11544059948) (lf 14429642899) (lf 14429642899)) (node (lf 12685058205) (lf 8265096193911231774748) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 9298077853035035983936) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 1108016360619688046) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 112161125417036) (lf 352291) (lf 352291)) (node (lf 13356277897) (lf 963857187447881758) (lf 13356277897) (lf 13356277897)) (node (lf 24160051302) (lf 85221278810120) (lf 24160051302) (lf 24160051302)) (node (lf 3506497) (lf 936838888352776228) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p31769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c3f8833ea31b07f4140809521fe08aa8c5c12d095a010c0a2516183fa45828c4c0350125454e26c9152a30f1fe43d351858bbe11941f851538772454a8a0c4e305f24502802cfb71fc6401417482c90962310a8a9c5e722a6214e17a9164900f081484744cb8dba0c3a264c4c90a0e132a2c4c4ad008613fc4298859118621a440388bb07a61624364517980e245e242dc12d095a05d427f87a70ff2216a8c1c6dd09ed454e8a983f2a3030fc4878c0ff0f2e20523e4d0f10f9145fe402879f91821e7a8bec2f90d9145ee17a8230a2f345648a9809783fa025a8bbc6030c3d45d609681748b4f16942d3802ea2e70ee417e913f22ca454e8a98818a2e3018c049516f89d614828b6c6cd0b5521e63fc88bc901b230c43c859a847b081411e47698ed22032458c8c11161441e40c864d10d222822f2c1f5190d025e2f29106812b02540008096860b0c1411e516b876e00e41e951698f561eda87dc25306bd1b2e87d88068d8f1b2c2c786c6a2cf00e427c516583fa179c1185163919221b42b9515d83fa0bd4118915d0f914586140822ea2bf09e408a515d91821df404a515b9032454c11750038522400a8acc3b90bc6135c1f9515785de08f28aac5db05ea44e48799150a2a721a43e751518b5e17f28a7c5fd07e245368768888a2970a0c11744f9876e16f425583d289ef13dc28784f8a293125c27a51478cfa172c2d55145833e3eda8a1c4ad07a5450689f914102e905c61dc83f302e245061768816a27f178c27183f2a27b4474032913b91221e16049831190d21e12187c30f06960c42020c1fb008144e60fe912ea26f07f417b823121e617fa89ac7cb0f2f22dc3cb513383fa08bc898d0ff012544be2ed806d046144b60fe812d05ea08c40ba87cd8f9a0bb644f87a285d30bb41a182e8a25706b43818551073a1c9c82581d2a11f021c8475129830a15a427a512782a615042635125a24a34cc1b98c9ca24b0da41b18365194d448e285850507521cc2890c6d70979447e1018053043d44762ec85fca237173c1135119874a0c22132c7f91125084e0fd803d04ca084a88bc0b302150936087824d016609d23fbc33f10061fda3f3c8bf0fcd44561378277049a039a889c0b301cd44460db81b101cd126624c8682a21f204c454c8c311514436059810ca217081c126802ea2130194463510785ee08c2882c5e707e30ee41f85103877201c41f95101840a17bc2d550ff82261df287ec281153d1f0e04887c321f7230c3bf50f9911a1f6e45b87daa1ef17ec87ac22f21e7044c444483990d220e2878c8c10fad231e1dc83f10122204640888c10ef9211645f88448d0316ac38686810a41085e0fd9085042d1dbe463876f10da15d2877c36707650f461db83d087db0ee41f650ed91822042875c50d0a3e111a874c1fb042519fe386867ea1cf0edc2d983d08cff19fc2904041858a16d40208214a1cb16cc2fe47e986361f2446087e8a1c71acc38e50e18822149c21b50df830a15a40ee40ef8ad60ebc39940eb81d6005c07750dd8a7a0f5422346e78e16159c3738730a1b706b41cc80fb03a9436623c8674a1af1abc34f85aaa1ab0dcc30e8714a1a721c443987fea1a31c2429f86a50e41433e1d18732a19b13a43b987b8a19706ac2ba84af037d1c7e2a1871ea1931c2438e871f0cfa17142d5475f840601342e682db04491d76009875f0eb9431e307842087f702141fd50c58e161b34398850f0d05430e2bb87292183234443543fb878213bc2f883faa17f0eb439a50bd8baa17fa85dc5b5042542e619486fa897b0ea439744bb897612f429050b78ade07e2853c0090002429a85ac2b906bd42ce29e844aa1631ab437c4857a1521faa3b2c76510ae13fa39ac70b0e691fb644f87eca15f0efc101805b005d22b685685fc8f37230c3cd489d918222723b4c769115939ce7398e710a4142b6854888aa15721a440650a991861f0a05cc1b70171429e2d985fd20f60f4a84fc89f10ad1ed684f87b4a14b190414c50a388d241563ba87ba905f415441750a18be608f211fc205047d427e469886a82af052c0ab802ea13b092c14c509b8a7a131284cc3c107f5425e1e085f507f5425610285f5047d422e31a908a913320243c7c8b70f1d20ae469882a8f3b227c3ce47e5916e22623bcc7790fc9424e384871ea123230c403508f8bea08f2846c86b1093234c424508b88f21122844c7ab10d91dd63ba882ea10f414443647738ee62132842c80d10d21f1a841c37920d5420627f88071186214a83fc7e3117e1eb2397c70b0e5d41f62fe907b900e230c4455079836606dc08650778fc622fc465507584960a52839c777119941c605d861320d541be46888c4853b0c4c1a9829ca0db081c104835ea0d7092c13950698e120e1431e872090ef1c0443b5067a0ae0eca832c7fd0f5723243d5506387860f14290506181c2086413a505f82721a14263505d8562416e125837d06bd41660d58537037d415e82887fc90ef14dc389411391821f22088c111003e044a400c77910011d6e3ad88770b35415645288d6a0a7125c26350519192231a827c7fb209b234c3da504b91b21ef643987bc91a3234c4685049817609ca823c37d04dd1ec646888d30ff51dde3bb87b0a08b06ac2958367037d410e0d68553071e074a820c41d088940fe30883590a41) (ReplayFast.packedGroup 6 0x17fc4448113033e176c7d8915b1f8646c47d650a18a7213127f3d0a1211d180684781130c013ec67f385db1f6143ce3058866a1c716c42fe5009807e4022870c5bd07a523267e2845911913f9680584db20253f7e3f680128ec31d8407f48bf850222fa7e0c5d907e245342ff48c99f8201a44648fc49f633f7c7d88fe723623f927fcc2c91ff1437e2c383d08ec31e5c3b050db898a145c2234ffb89b2136c7fd4837906e2022300c8890bff18042c385fea1ab22242fb4ff788b611647fb50cf8ad60772865c1c903f1431e20f80b89d6f3ad475b8520853b0e9414e50bf885a0f4285dc3d10b0e0fc283dd07b21c9428687990e4a12b43942d98043111642441e9508f80d2468a834c5db045d40fe12c82bf0ef5402621690e6a00f1bf433e86fa91a716247d08fd71193179c14088a5914a3fba461c5b10c0123061d2830a917f03fc89a822e9173143c26348b780d640142f38281114b206c896822e913f17bc11d48878f3a004a442c52b219505c603781709107176c89b488180c644ca43fc5db21ed21f62ed90f490f7176c8d7428f8bbe0a3a3f4c0630fd121ce038915290e31c3c81f486980c64582433c3bf228d2196038917290c70ee489f485380e2214a0fdc1fb2175218638090d490bf1c24871480388e643820dfc1ab037d07560d681d48e2f1c0438b421183f6084210ac1fb042907060d581c0838706ac0e143cd876e0f321e7c3b7079d075e0d681d683a706b40e941d1835a0742115c1fd04550fce1dc83f2845f07f4117422d83fa08b2395c7030e551c9e38187268e4b1c0c39247138e021c4a1f7c3b907dd1c5638087148e531c0c39447bf90061efa3d9c8030f652076439881c905321cc43847f990e620a23b5c7f90ed51e663fc87988f0f1fe43c347df90d21f7a3c4c8690f111d9e434876690b321a442c481990d220623d2c8690f491e464348790904f22944134047917e011a3f1c8bf0fc51fd646487f48ef723243bd476391921d8a412c8c91049207e469881e8163234c0584771913e1dc242ec89f11711f5645b87d48edb22dc3b64837916e20da3f9c8c30fe50abe46182ae8f1b230c3c647e191821f823e9c8c10fa51d6646087588bd3221c2f445c3910a170a420c8830b85166e440859a907f21fc2cd483d90fa166a41dc87b0b35140e433850290472184281482190c6140a40fc85d0a05207643285028feb217c2814495908212523f9c83d09291f8641d84948fbf20fc24a441b9046106a3eac81f08351f4e40e841a8f13208420d433f8fea0cfa3bdc7f3067d0abe3ef82ae8ee31f8415742498faa09223b6c7d3049102c63c480b080e71dec03940478ee2011a3b1c76d008d004e3b180128ec31d8400947598eb2004a3b3c76700251dae3b58012a00b179c038845907e1400e0359184a00301c48b24fff8406446a24cc70d0931084e2dd82129fdf01c48824fe98366437a7f1c3c3218d1c7e384871e9fab157486d4fc78e16433a09bc1b5026d1a0e38686828e5b1c2c39647318e161cc2399c70b0e6508ee102823a8473081411c4421878610820e4c1b10391089e1018226844b080c112422184060882111c203044508de102823687c70efc1f146118e1e184238ec7090e391c6e384871a8e331c2438c42bb84120aea10fc203043d07760d981dc8e431c24390487786ea21da7cfc08321411b9e1d486e681df1c2c0774f83810e4252449c54320d1162603580711f2d0bd61a9834d061509de7c1819904ed05ee0bd802e8463176c0fe91ad04610b5e16b835e84ef3f1c13b806f1fde3e0c1ff8fe91ffe16240338f9f0bea01e410291b5200608ea13bd0bf05e909c6138834504ed1f4636e86f88b1342fc2c447cd8a060cfc8ab88648f4701b40fe91750f9a44ba2c4cfc71faa01b417acfc70f463e0c8008fe30b123f540fe85db05ea44bc3e887f9112643941ff8fe88b1340043d182051ffe3f1c7c183ff211e3fa417783b7201216247f48f830dd6067c26490048b13401c2eb84db0b1245128dad0011f0617548d89144a367010c8a1505d874a41728abc8730fe945060ec810aa25b1fe43e847a39f06067c3d150f583fa42f414190f4a1ef07f414190f68f471e8c85fc1a51f053ede2b390be8f473edc8008fef0bb23f8c7ff87a31faa46cc89647a39fde40047f18fff1f6e17641dc8f83040a01e48d98fc7025a13648a083f3200e205c2f9889f0f46455c8ba51b383323e0a896cfc709b244b28d8c04321ca41ec8a148798d921e9e43c87a6909b140c42684e8a35f025c8d6d0f30bf942861028307214145061dc9140860b081418248439192210a8a1c3b70b66450a8d3c0390125467e1dc91a687a70edc1e9517b83fa08c28adc1fd0bb645ea147c1fd230a0a3c8ad4f83a33e3e0a8d5c7f90f0e02528cfc09520021e1c3fc8893233e161c30051a98b6244728d2c2052349469e26c83f2a29707f48a5484d909a22fc43051a58606423a8d1c5db22c146862d991638baa17ea25ac4b522c6210a182c5f30609467e2ff9000a33b021c84b519ba0f64472132c78704ca17ea8b7c2650f0d13b6276916ea33314f4263400b801603fa2c9c64d0b261b22861c5512185225e4618896a32f16f425886968fd30bdc3f480968f2723043c9519584c616e42199176a3271f241515191822a463e13c82a28fe3)) (q (ReplayFast.packedGroup 6 0x1fc11b51c3873a157c39451bb8b92088a88ec1392239070e1b881c30d1e1ecc46791ba8ea71d4c84951c184ae0b32852c0f1214908862e48220a37f1b5c39851bd8b9a172439051bb8c3a14cc38b51b9870e424a430c53310c141de3479076a36f1cfc8dac65b224110e62088438a35f1a9c38e51a3846644628cfc62f0c4a16aa8c4c68510ed46161c88726a2e70dbc3478712a26f0e1489b40c981a603228b2c89f061d0326064802ea2b714442255157903a23328a9c6b702c60c3a8a7c4c70a2e112a3fcc7f9086945362088434a2970564263507786de41dc38951478fce1ee289bc53b226d451632d83ad052a01fc14c514191a21ca289fc49b026d44ee0818292a26f1d3c88b41d78aba03ec0eb513586ea14dc3098714a25f0544173512d892e13ca88ec68505cd446e03f802ea22f18cc84951058c6a43e606d827288d7415423550f7873a1c9c87ad04b03a943c607d855d0e06192c235882d10621dd43fa87bf11ae075c270872a905f156c208882ea1c302ec3098272a17f192c3945077a0ee0b3a417c729105e11aa85dc35304dd42b640e88d8a12f1b0c39341c386d614b4062814303851ebe41387ae8ff31fe4466508182c61adc186481180c6179c049881107e500f62e0803ca0f712b4021908107a50aee0268222838f01440b081b1038e148209ac135057540f601b87c3202940ee7f887c68d9700d48c486cb228540e625890e0a06b424403181fd007216cc3ae83d307a21064296846b10431dd4410489f80fe227a132c265201540ce01a8812a05b014c1114211858a0842810c5cf00b63e9a80cc0570b9a0b8411250158b6a00f27f1c5cf00b60f8a7c2c0b51fc501b681d806d1f0a404e04a881b8622206a808c7db054540362da85d5115a00f2805c0331ffb017c0484ffb806617547f54ff981261dfc854803c9fef108c1e84ff58bf63fce4488ff1862202527f6c5b31fd744ec2fd4fe78baa115c8a74fe187a60f44296848b0872209c4104fd984be0a8a7ebc5e122953f4e0ba84cd2131194616c82248c9f0b1c7e9458d8c9e16343284fd38b7e08527e8c5c1217d3f360ac82e69f9310743084fc585620c327e0c07d22813efe2fa823a918f177c032803308ae231a01ec03d04be43a27d6c5cd04493eae0228215215a44727ccc2b1074a0c32036c0a500d93e5615190f90bfd3e4628284f490af0df4835485382fe04da40dc8910bfd204e25683d280db0664036431d858a010442b831c80db40ec81c806d20660ffc81685ff11164244429406d80da40e41f284f71f9a13647d58067207617641f988132122206c81a8403205a214e8d98f9890373f3426c8fab02e3116456b406d9f5a3e447e6903900ea3f0480c806d1f2a40cc26c85e707e6206c89688532042068c7df812d02e2072c88b8279045d3e561ff902d1f2a40ea7e0c0751f5a3e4402480b3040a3f0481983c10bea201c017823b074a0adc0d2830c9f8301d444f903d1f9a40e403784d90bbe0fcc40c889120764394337840320593ec62e090e9210a0f4a7d6c0bb1f5a40cc1ff8401205a40d4224842d14e93eb681c8fcd07ca136427b8a7a9f4f08f411d822520ba088a7d2c5cf04493e8e1a682729f43173c1114f9d9f1213643b2c765102d3e6e026821e9f33067c7df4f958bb6439444588892122044c81c91b31f7e068c0cb90211f5a3f32227c5db1fcd11262248509089d22962f380710506115c45243cf80860f3a7c9c6350cdd227e148889e860f41ec8044231846201e41838f93212e3e727c9c30704623e847cd8fa50bbe06647ca806f09b23e2440b82ed00f2067c0d28f931f3245d417782f9047a17cc7d34f9b9f4201e42f7823d05de067c0cc8f931f2a01bc26c917505da205c7c485d91f453e26037919e90b719dc27c86c910ba202a41ac86b0ae91e5e01f842d0f2d20562ba87f510d91e5e23a88351066424487690ba860f216c035827708b208c403c8f9b20163ec40918f89014e3ed480885ef047608f413c80ff0f2e20541f7915909b2404c1838fc89f6b01ac801828521e13ec67cd900b04ee216c22c8ad709b206647e44f9b90b609dc22c806b1f81216e0d2885a9f0f17dc364885d111d216e118807904ee3ec442d8f9b0bde42647f984050bfe223444787db0fda3ed4091823b1f0e09e415182631fea198c7fe4fb580f217bc84c8fe1040a067c53d8199047608f47da86551f8a0bbc7fd831b10ce3fe27dcc2b909313ec60528a769f5f094c2d54f9ba12e3fda469c88b0bed232626083e2913317642d9914e846308c47d0823103323e547cb88991f3a179c2c484d907e6206c89688531f7122661ff8fa11f463e6c2ed90e5111642448d9819f1f2520de41b90088c0316e4053803f04c6031c44c83d0846309dc0d28199033e029411883e508b2232446984d914f508c61188faf1fae3f647e985ff07fe222c7e89091236508c603480a50c023fac1ff8fb104611806300900a9fd718047f9485b9fe201ec42d4fe58856439a7e1c4ad09fd0f3e25683ce9f7714ec38c4fb9834a3e627d9c5ed21313eb6036915a90b7116c84c85ed20191e8e40f87a8846308c47f590131f923f947dc82fd10b508c62ed87a30b6646c41188fad05fa3eea3d1cfc31fda3ecc17e84db0f453ec60348fb1033e3fac7dc84ad14f2132437590149f63) (ReplayFast.packedGroup 6 0x42c71d85af101e40ec132480f806206d40db90af00ae38b470d8e3722861f168d5880e84cb47fc8748e228217042c2d28031068e0d6413987c512b201941328feb1cd248241488ed30bce44ca7f5c0650b5e17647f5426580ca00c413286011dfa016c75d87c3042509962d785d904c92566018895904c63c648fe877f0fb20a8c13c92091ffa397a8fec5af0a3e06d428a850d0a3606dc84890a904263adc8578ef121ff10cc1e849598a3e14341fe844d12b2457c1318e5d0866121454549598c02256260fd0ff2015256677e88979036402a3e2c2630b4a00c444b842f240e3cbc02d8277202a1f143e387db06220a8c13c92091ffa398a44bc51f0a1a112c1a3835904e625623eec0630bb644ca3e4c1b1163a143428d87c88c0310cc30047c1913642ac1e8410b86b2042c13c85a5068e09cc3e080310fba225c6eb804f009a38b48ff8e230b72307a7f8d0a90fb1225e13182a30fb2225c8549195042639c6738805b009e379a738cdef009a3aca3eec51f0a1a390c70382631ce11f0608582790fba1f0260fd0e9136340443e247dd8216169402b827913611e1615187850fb926c60db81b5215e02543bf878121221f6c15182631c5a386c2dc90331c6d1f068ff82a31fe21f72085c7c10216307c6f3834706b209cc2d289b123fe06dc0d980950f021f6c7fd91fca403154c8ee51fd822a395a60fcc1f068e0d6413985a50f8226c430191ff0b76084c3e287e50c3e10bc3ed8ffb054a06dc0d991fd022a398a8fec1b7036604541d881b1036612140fc85831ced307e1a3835904e616943e089b123fe0d1c1ac8273036e06cc9068c1882170d1c1ac82730b4a1f044d891ff183e388c2dd804f0c0600c487487c50fca187c903810b1c320a1460c410b836e06cc0854c1f8a1a147c2d2804f089a0d1c1ac82730f8226c430191ff036e06cc60f85bb04261f143f287db232a187c9038ffb021639727fdc2850545307e0278c1f1d6526c68ff851f0a1a390c76089b11c0e39c6027844d183e3c124d8ce43006229ac10987c50f8e1e3c4d84c1f8866307a4d8c311136204847fe8e709363390c28f850d08963cdc217851f0a2a143428d81b70366323c5d880c701e6045473947c1868e0d64139851f036a14340db90af089a1f047828e43086625661318c1e8f93050c2628cc68f83143428f81b7036a42bc22685a5009a00c41a3835904e61f247168dd70b721f04712823b0ba647f471d47c9836e06cc13187c90866323c4ac8115241525666478515069e08ec2f987351996192c66247c984c637bc3e48ec3047617d47788efd00ca16bc7fd47c9850630622f0c2830bc2018c15187c9045d1f060db81b305061784031822f0f9e0c4408a8ffd1c3116961a3835904e6255c3e0834706b209cc0da834f036e48048ff89b50b4a0a6414a8205005e0efc4ac9207024223ba4acce3f24063af22d2d1ff036a06dc4d889591ede0a0c76b8205005e169411d4959936206dc0d98115036a06dc9058205005e0efc4ac520d850a045470c51ffa41a47fc71f52018f820d1c1ac82730a3e06d41a7850d036e11341df802f040a0a54904920b136248349008e3ea41b097c1318ebca417482c14282811db5482e28f85150a1a146c72c82831ce548260db81b30229481676182811cb948067128e191c460a0413089b092af06d40db92008f831f041a3835904e606d40db895704c2098c9008e22a26706dc0d9811504f244ca900c2230406167c0174957868e0d6413992010f824814286851f089a255c83c89b50242481a4dbc38f076526d60da81b7136a26dc0175207a40e10bc2158e2ca40f38cc2198ef49373047483c495786b206d41a781b703660a4c4d88959005e26e44ab9207136925660d989bb136e2564903c0fb1cba10cc70c5205868e0d6413981b7036a0efc4bf802e823f047c83c515f824241e23e0c34706b209cc0da81b71c7e1f0401782031d7a097c4bf47c1868e0d6413992011dae38fc0db81b3077e0f047808f1d007e179c03892051d7a097c2e090e922be1f02902c59f0445457e0899161045e457c736410b823e042a900c1b5036e0814017859f240238fc90182231d793fb603285d91fd9480e12f8980a403143428f83bf089a0f0490082610b7626dc9018e2d1c5e011471d85d9115a07ea901c3bf086610bc77a83bf0cce3c32900c59f077e480413189b70866088c75952018446388a4d8c1b5036e26c44d7802ea3ff098471151fd809a3fd46eb485f8a7e0e0442f476589ae1d948ac51fb818a0702316c6230c5a16aa3d7c3c5078213ca21cc4730a4e03140e087af087147e62e385c5098547de29490670e2946e63a491b8a3eb15a436e819109e947ce3a483870a8e475c849869923d547c6387860f8c1e14828f7c207040a0a4a1ecc47907b2103a820c4790c62150c24b83d523c6130c82090d6a3db154438181ab0a561fd221cc527087147ae31586210b551a8635086b10b5547a6318844ca3cf42242ba51e5a11215da8f1c3f50809478606f81c8a3bf145c28884f4a3bb07548edc7b50ae947662a8855317e1475e1c3871ca3ab151c8dc429b8daa159c398429785360d3414b51d38c6211128e8c48b103d473e3a291cd8cb647228e5c15309890bd617a8294a3930eb439947538a761d4a11cc5f30471471e28384f4a38b))) (q (q (ReplayFast.packedGroup 6 0x20de84a84ad1c6d08fe4e48797036a06dc1f2823f1c4638ec72184090b82265c7f3802f00d6028483c8e18847f097c2168ebb1d8220dc11f47c984760a64086c11d02191f1e719825f04ed1e5e4c08e2c8b130ca40c586dd0619045608a9079022a047401e42118a3e1454286851b1c5e097c75b4115868e0d6447a826d022a00f43e482110b12097c3cb90150f8e42ac45f9009240922fe02788be8f2f39a41408ed28b133ac41408e5684231f241a78359052616241a388f504da00f40d88211135e24d412f80c51d6a271c1ff90ea842304541a783590526162401e851f036a14340db89c9088e08443cb802e939306d40db83bf009e00ba3e4c34f06b20a4c2c4803d1c5e389470c82810f91265639b871c8f930f040da81b70f2e260c0174797814229b22c4c11506b20d3c3e482930b12389470c8459050230ca2c4c34f06b21f24149851f0f2e0d1c47a826d022a00f42868995088e272421689ff0b12097c0fdc0a103f5162675885891cae179c22c80a7050246024ffc1b5036e00bc4da8c1913fd26560da81b7009e00bc4bf89951833097c22c8e5693933acc72e8ec304be11641408c909373028451f8a75018a29aa3cbc7c90f2d260612f8eb28f2f0d6428f850d077e111c08a834f0f2d23d608a803d0a3e0d640da834f0a1a06dc10190af009a111c01782110f921e5e14988f5130226e472c8ec308b201ac3cb49b98bce0a0472e83071cd126064e489cb085a116472e48f59c4a3864478c4590502272a3e4c9b9007908461e0803d1c5e3bc4216890b023a0f047638359069e0a4c72f82811391045601e81b5036e045478983c10422080c026802e842308447658e33007a0d641a3834f04da09dc12f811d0526398c1408c18822b3b2c01e82110f9238cc08a810a917f06d40db897f130200ba08ac5e700e206dc0d981151cc6029c45f84651e6e231e3318f428f930d641a7811d0525084683c8ecb1c6600f41ac81b5068e0d3c0db82931cc60a0447a88f1005e0134136827704be2a0a01ed00d0f9200f410844099c5e115c72143cf9e0a397444f8ec2847f115c23a4211836a06dc71d821104be08fa108ce3b1bfe3cbc78c81b5036e084411fcebb215e1022108c21100ca00cc0db81b3118e02447fc8f5f0efe161c3c6880f1cd244cc08a82911da508460328033036a06dc0d9842d1dfa42bc75d825f01223fe43c085870fb6442422c91911cd100f63e48fb51bfe00f471d81b7036a42bc75d825f0782081401780591d0e00c411f8ea7012a1dfc854821103363ba211fc5f51fa6084c1778781047e1f6c8c7403d8f9240346ff8fb51dfa06dc0da83c1040a00bc0188e3b1e5e00f475d80571d0e10b404a877f21220f3c7a24fd380c204b4047877d0f3e3f4a7b4c6631ed13f6634c86829fa33f64759403d807a42147e84fb5a01a1f241ac81b5068e06dc71d8dff1e5e3b4c01980631f6a3bf4857826d1d76097c53581291ff2161c8994fb580c600cc21680910efe1df4848811307a2161c434822f1f6a39a28afc033226140363e4900d1c763d7c6ff8033235647fc8af8ed300c644c68988fd6a2bf0f040da81b7040a00bc02c80571dfa3aec01e87c70622402c8af8e68a3ff1f246ff91ab201a3a1c286851b07fa131471d83fd1dfa3d1425681b1012a1dfc3c090910fb60f3c8ff80c5090a293a8ffcf5f231e48247348285186946ae3e4900d06b20d3c78c91ab0f9240347af8e3b036e06cc7b781151cd147f67128edb1d8e3dbc72c51aba2be0a628a1c47b20f140ee19182e6a01b19940854ffd806e00cc7114ff3822621a47344feb923213f448a4fb584f248223e4d0130f913ec67f990bc8f931f246fd4f7f80e221fa7b7c0a708ca3ed23e4c10b036a06dc3e490131bae37bc8578de7201a3b8670386631c2539c673885ef0bd63b82738cf7f0be63b6a4acc06507e51f262d981b503621f242fe91b11116224484890a9062202546eb8ddf007e00f41e984f91bce128470580570fbb0b840b047c98f92222c2ff47c98bb617640da81b7212242a48d985ff11220c4404a8dd71be637a46ef803d040a379c02b83c1005d16ee30591008b4f0efc1e0840a8b4b08641364265836a06dc2d34217878e1f2410b83d083f710b4545410b821616941328e0300963a2c0268ebd23fe07ec780803112b23ec2132c10b0b4a07ec7808e3f0062099475e80571d163d6c2dd87dd1ce23dba3eed20905221f7476b4e718baa42544acc4ad1e9116ee08585a503f63c040188e3f04ca3af402b8f5b1d1639b402f86cb1e9109967ad803d0f8e0c448058091201a39b40318f6f24120a4476b41fb83f638fa109c061011907ee0278e0300b63af404a877f215240547ad410b8b4a0d1c1ac82730a3e143408581fb04c60994027844d014216ec7388213240e2a2a109c4011dfa084c77845bb84c610cc54542138b76084a407c0a7018d09962d2810b03f6203c28f850d12b20f1c219844d04c925667388def0b760ff46ff8df304271764456821284cb1694085834706b209cc0fd880f04c6457c6ed860104c9203e131834706b209cc28f850d089637dc2178265078e103a132c1b1163a0d1c1aa8e711bde082c02c8ddf07ba331c0a18c9f065e0b8a0fdc0311bae013c026804b1c5a47fc7118e1b1c7607ec3e390ab228638da085c5a50062) (ReplayFast.packedGroup 6 0xdc1df80910efa044c4088f1d106f206476b908f1eb520660da81b7040a021c017481181363af401b822b1cda116488485e31eee1bbc7bc47c381363af478085c1008a11c4286851f088a08ac73680971c7e06c40db87c31c06017c04883f30efe095484880ed00a23a2c8198f488f870d641a381b1036e012413780ec87e7170402287c321d108ae04d80971c7e11c41ac834704de04640c9c51f036214340db80eb01ca0154222409b812e38fc238851f036a14340db820300a6064c76b809b215e00bc78084450782444478e80710bce08ac08b8e03007244ca115c0971c7e06dc02981b50136080c01783c11e3a064c76b8359069e39b414988f08137026c1f98eaa813708ac78e81931dae0d641a78163102239b422c8293013643f2408c0751c06064c76b822b1e3a179c02e80971c7e06cc04a877d022608bc13c811902210fce1158f1d03263b5c03e88b71cd9026e078809b011108ae0428eab010239b403d8e0300ba064c76b8359069e06cc149828117260fdc61b816d2319064e0c98079010e0846238840c8327064c0db81b50406025c71f8053005e0f0478e82111cd9064e04b8e3f036e014c238850d0a3e06d485784450232444204bc0bb012e39b411581931c06025c73684710176042c019806301221df487681130efe07f428f850d0176112c0d881b3010201f478e8eab0772179c80083f302da05a45cd8ae3017e1d72204c081081908ae76b807f0079064e04b8e6d017601d408540978176025c701819308b23c7403d810a8327064c76b80f108e2147c28680bb08960d641a381b1069e09cc14982811666341c0628c908327025c70180bb00f2042a04bc0f108e2147c28680bb08960d641a381b10116025c01e82730252021c2048f1c81fb00540854097814e017c76b80971d5600cc805877d050203f204bced700be402c3be8193022645ec17780968327176c7ad40978efa43b402f81b50366401478e8085032613bc036809703363bb207ec1fd0f26044c117822b01fa16440b287588813116420447cf8abe07523e4c081241101ae7908ead1db601ac7a647c78a6e0dd438a4797a09e0eca3c2c0871f7d1e0629b87148b530c1427a4409949a2a340628acc854b06c40d981f8847f0264094408d847e198c01e805d068e06c41a781b303f20ec41da832b03420694537811f1c9e06c451f88e911ca00cc046877f0f021f6c1528a750c6a29ac05e875d02763a52152c0c5054908fe33185150a1a16120b8c1b314aa147c1ac8515069e143428d829914ee29b407d8e631ce6482c22b80871cbd04861a3835904e600f4043808100ba1994090920b00661e12090c03d00ba3894721828323263f5a08fc03d023e376c040840d007a047c6ed8dd702e209e409041719bb601fc6f4805d010237cc2f3822f0f961f6c11f8e03002a05c2090c1b30242044208fcdd7007a005408f8df3010e37a41408dff211e1f2c3ed823f1c0605c60b882a2879f221c0a2426588b62a7a11fc263054507ee21e8272823f047c6fd417184aa099208fc3e501e200f428a851b023e37a40418de309e613640fd8df7025205c20fdc03d023e37a40418de309b2145428d83e509e6375c1ac8347036607ec1428e070cca09cc7018263176e03ec66741fb807a047c6f480831bc6145428d83e509e607ec11f84d91bae0d641a382731c06098c2428a9084cb097c8dd8de6847f0d64078834f042f199414c41fb807a020c6f184d90a2a146c1f284f3090a2a8a08fc03d0bce01748b087cf0226206444491591c1e37fc8d48e0b0dd6384a086c6d509e101ae26c8810807b01ac01e8359068e0434101826d12fe07ec12f811f040a38941a791ef1c320a044c141fb836224bc1018e23018a264c23d88e6821b00f405181b5036e0434017411589b22892086c06b007a049c475406b80d60434463810a81431764872406b847e028408a810d0bde08ec13c81fb0c8200f410289c90452085c77883cf0bb201ac05384592301085e0db81b5022a081410b802f03f6147c286803d1392111c21680a51215085e08a851f0a1a00f410289c9088e07ec1ac8347009a09b410b423f822a00f410281b5036e0f04051802e842f06c44dc40a1822a147c286803d040a2724223810d113e07ec1ac81b5068e06dc77e842d007e02841e0802f009a012c1368ebb1d0e097c2e08216814339a40da81b71e3211645008acd014200ba0fdce3b022a043444f8e19007a08140da81b703f6013401783c11c5e1164052891083f7081470c81b5036e07ec01783c11c5e084622c899683f708144e48e2d0096386c0fd83051c96175c41b41fb8096386c711834706aa38a417182c5014229ba086c03d022a08140da81b7042207ec7198f2f021a0f047df802f04f2013413b89b1202904360fd8f37007a38cc0db81b31e263dbc0868e6283f700f408a8359069e06dc0d981fb009a09943e441fb807a0454108851f0a1a08144e4844702160d641a3826d047e012c2048fbf04f216a40fd8efd1d663f447f890148b5322fc71644098a3e14342238c21081207ec77884571e0908fe0da81b7005e26d42cf85a90c7e26ec33984730e9e2702108c255047e08443e3423f809a255a108c20513921e5c0da81b7047e08441e0802f009622fc12f8ebb1d8223d62ea8306917f38ec7218e1b0baa)) (q (ReplayFast.packedGroup 6 0x25e01b8077011a02046f9807f1bd2012c6fb88a51dc1023601b8077023e06cc886803700ee046408f407781fa012c04b809d00ed01162e080450119028631a80e6811b0f4484290e880d70464886405d824a024a01bc06b202600dc77e803902e23b4c0508f1900ba179c0318091011a3fcc3be405da02605c4769806300d6012c02e810b1d75028680981711da6018c03580371dfa00e402581b1036e028400a808100ba39a40488ebb0efe1df41349091022603b48b0842321bd02861e0901300d606d40db80a11d76080c029802e814301ac0b890131da6018c01b8efd007202443bf90910b82017402880a11d0d05c6809806b006e3bf40b883c1103201440298e871d76170404a8f450efe42448194171806e3bf401c804b036206dc78c806502e23aec134805301da0394211844101223cbc3bf909107a204642c38e6908b244220b8c065006e3bf402e80511d0e1704032803901221dfc84880a190263d1202ec0371dfa170401c81b1036e02441f9877f04aa42447fb80ec806f012c0da81b1036e0efc02a844301da444412a82691d7600dc0508ed3040a20640178f1900ba01fc04180911cd23a9c3bf877d215243b4874900310c616fc7af8f671ce205c2050c0370116018c048877f0efa42a408990e90b0e21a41178e6904f2046c3e4840c811b018c00a8031226501ae01e805d011a028403f807d037606f40358e251d8e3a6401985d901221df48768f891d9d01ae01e80a100fe06ec04681bd00fa01742ed806b006638bc70f81931c863dfc8ae85b11c521bb4723406b807a0174048877d022641a4141803d00fe01f403541bd807a017471d8ed322be3d7a0ddc04b0cca0234045840c8327387c71288651c95028604680a11e3238bc44b8e5e8143023401e805d032617640dd8083037a00cc04891090efa0c4487688910142394c7c48e64814300f4041804b08b211940508ea10cca3ab2050c5d900ba012c01188631f1202840e386651e99071e1148e710bb2012c77a8f371e7e182c43390e31e7506f62ec8e1f012a1df48768f891c6d06ee01e805d009606ec0198e191c4a0a3c45b8e430cca38ca0ddc03d00ba012c28f85150a1a146c048877d022606ec72c8fd71ce6198c73b41bb807a0174048877d0226176488484590096423c8fe86651d9506a621190e68327012c7348e3b1ede3da47af4171a1e63d8a090c6650095023601e808b009602040908129011a05c2090c03d010e048402e804b0cca064c7698eb1207a38920c9c03d00ba064c7af8ec1207a390a0c9cffd007a01748984121807a005402585c9044609541a7808106b2021c149808b0326482c53681210251064e01e808100961994094808c8217014c085400b801605d208ac769232d042e2e48269044501de0d881b7007a01dc88840fd8246026401e4097802a012401e40938882444203bc63501c9012e04b8f330126380c2008f1d1eb6064c78080771d7a17048cd80971e66024c70184011e3a3d6c7a481931e0201dc75e85c1008a06d40d883d310261284745804b02c20af47d540938116024c0c9840a8127064c78080771d7a01140858093022a3a2c03b8ebd03263c042e0804506ba147c0da81b10a2a146c3bf909121520f4c10a84a1057a05840e380fc82d307340e787cc8217045474583c100ba018c76b881900a2042a08ac0771d7a3d240c98f010b8201143e2881280ef01dc00a8053021501de7ad820303263c0404b8f33036a1454286851b036e05a470184011e923c740d48f73098612ac03b809d032e00bc75587af022901de04b8f3302d2380c7a481a903263c042008f1d0bb216cc10181b5068e0d540db8e8b0086204c40290ed1f123aac03b802f0b3e08940ce82e68353025c79981691c06100478e85d91e92064c780901923623a2a0b4c1931e0216cc10181b5036206dc01c81691e3a0f040178f4900ba1b2c74580930efe42441e9916709421f747b941698bb2064c78085b3037605a48058311112208aa0b4c0bb032601942ec8f0100720edc04b8dd5035239b40489109007a1dfc3be831100fa01fc08990ed11223aac76b8959234244e426f855502d240d20ddc06503263c0401c80971e6606c40db81b31c7e06ec736811b01ce450c211807f07a2044476b880504f21f0a0ddc1931e02025c6ea81a900ca00e404891090efe1df4231845f212243b47f089588327025c79981bb1c7e04940c941bb812e3ccc2018e031e9220dc74588111d7a06dc0da90af00660ff478e806507723d6c2ec8dd5035206c40d980930efe1df408990ed12b23e241f88555099e3aac03e80831cda3b5c053845f03fa4004117875d055a0a3414380fb0c9e28f40de81bb0f9920de4088ebd00b6025c79984031c0600cc1fe8f1d00ca3d6c0da81b101260c4444891a91ee613043ee4811812e3ccc2018e0300663d6c2da83fd227a3c723e1c113045d193e04b8f33024a38fc60f8868845743947ad419380aa10fc888409b86b20d1c0d881b701ce03ac029826e812f11c411580971c7e026c1ac834704de048c0c9422b845639b4701805f01363af401b809110221dfc77690a90c9e3dcc3e18f1d08b244242f18f770dd63de23e1c09b1d7a380c01b822b1cda017c048877d0226025c71f87c300aa0efc41b4811812e38fc3e1805501363af41158e6d00be) (ReplayFast.packedGroup 6 0xc327afd05710ed3d6e2b4819103b93d363bb88d89da70e8c7694f058f663c127a4c6570e5d3ab63298eac9e8b146428584c4912f18cc44b4f438be61bd279fd06507650ff6245855907f93cee03a807905253cde0c391a285ab0d4c16a826e9e670f8c7f1805504d93b861be82191dc13cbe39e83b49e4319048e14f1d86ea41626f9c49d0d9e1a746f94f1983f2394e1be8e529d0f0e742af8e8723853b3e1ce8ece9cbb0dd472e430985620c22789c55b22813bb605d8eec9cbf0dd429b8e5e9e0b233c38b40a1814209b2780c559073a17040b68e8685a70b4c1af4efd8d0a1be2778c139034d3bb63bb81ce9dd30ac436b830a9caf0dd472b4ee1809209b2767c24b052641d407886411d9e1f3a76dc3a11da53b5e14c82930bde01e411e4ed38e8e0ed2767d04b23853b2e25787129d8f0eac82d48a58c5e2292761c6dd03220c324e0c541138108e6299842f0e2908de35d86c10eb64352041c2391f0608dc04184f69d630ac4725905d0e1a3ac2760c53d229d3af61b487129d771a9c75bc7490f893ad635b86ca9d6719047c94eb1856241741d2870f117d3ab63118fc89d571ab40ac82e88dd317ac3744ea78e9218cc10b4ea18c6a09c20c9c0ef0ca6064a38fc6310e3d3a662ad90be9d2b26c446d4e8b83120fdc27b4e87a096074a73bc6cb2102074a739c5070a2e11320ecc1d9034d39c60cc817103f139b61048de29cd3092c1d6865b037a307c2f990749ccb08d483a4e438722390a731d1c3214a1f3a72fc71520e6073a72ed0510f5614dc0e787150176184c42b4e598a0a456a72bd0510f560df429b864f039e1c541a990e09ca705446ed4e4f8e1e093c1af4e4b86fa086c35582e49c8f19043374e43918a233c0c0c51b136105ee0c0817a9bb7038c6ed4e3f8d561bf271dc21b0d560ba271bc73f224138ce3428e2f892e449a716c39903a938a60da82b320b5388e29b83751c4606fa6fdc6ab0df104260848dfa9c4b08640aa82e882b7056c8f04e23a0e621da70fc4791f25386e10c91129c330664205427586fa18bc10d82748477020c11d414d829a056c0174e138a7a2722707c3d50891382e3e484c89c0f122c1464e0387ae272a683c353068a0d646834dff86a60d141724dfb820e00ba6fbc149005d37ce15a8682822b04543ee4def85ca0b9c02b82229bd30ad434e90c49bcf1b547db4de3856600ba6efc37d20b641b415a85aa91e314f41ea88f10985376e2a281c893771b944dd4dd7939600540278dd5a132103260fc295183e0a62683d06d1f5e0d7a60fc07f0479306639f8672976f0ad41af4aa3877e0f042024a91843609c2204c24d081201d41264a2580aa0f8a4ffc5c71397103c202807b213127261ea8444938f0864138456b8ad60ebc39a49c182be072216cc37d0a8a038c0e482d904e1197e32f85aa93771b842d549b9849e3f224dac38b20cd26c640083b2935f21dc4cbc1390d0a13224c0c38f03a9255e1c180e304e524d60b6855903a524461ea88e491e3145c22248e582b21322464c2b103060c322e8c3d70ba1231e1ea84c8917f16ac45b8235061522de36886db0b5522961be821b112f092c13748878caa19642d5487f8e06430a434c5db22a11da61b491f688730dc421c43f18d5a1da2032c06507e1218e24b91ca842700d410948378a8647a2409c55f21ed1fce1bf912e8087010c40947df877a1f7a3f0c3bd0fc112561de87f2835f0ef424a40b1835e02c23b8c2010ee10abe10082ae849307fc124476d83fe1db23eac3bb0fa9106e1dd841a8f130eec3c447d387761f4a3bfc3710efd1b2e2af86ca8b830e5c2e042178702085a0e7c375039d20662a391b8902314bc8b947dd808640e23e6c06f10c501de2e580768f970f0440c47c980b63e823a9c37b0ea51f162a391d68f87016c7ff47af873a4134468855f0d96074c35b816309e91dfe29a91fa8efb14d41d9906523f505760ae81c88ed30ac40af903a8e0f157c462904d11a20754382c28523851b2e1ce87268c9f0dd429b87ab20a206fc88e88768b83155c84b45bf8da21b6c316451f8ac60ea4398451b8abe413446881d305f21c9a232c5510ae9118e2a6852b0ae9110632d873f01dd100e71c8e370a410ff686681d287e715ac1d787350652060c8b28170879f029c01d83ce86ab15d4156d0c10e4d0a3e2b583af0e610a36208852d0a050a1e282850f045f1ab48a5422b83060e9c18442178d4e1c6a10ac295053202cc88d41cf8a6e07020e6c6d50ded071e31e871e837b0eb432d872e83771b4c8b64193875e15ac07787310cae45b20b8c3af219d04962e285ba824300e47f6411f83b60eb408840fd8e0a1c1c3ad409780c641a2046c5b320fa459a03bc059119101768d6822e80971a9438e403780ee0174206803700ee01746ff808d1bb6047c02581b1036e0f0404b88191bd20a04227908f1bde1f2c22187db01da09541514097823e024e02a840e80bb012c0468359069e085c049820500ba00dc03b808d1bb637ec08f8dff0242381c14285d5012e37cc1e0881907fa01446f791b11bbd025e0da81b707ca11944e5802f00aa102a049c03700ee02346ed804b1bd201a40498df3051e199470340939bd20ff43328def1c0e37fc2d9887e80bb01dc01b811f0096005402e408d806e01dc08f804b011a005404b811b0125)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4410a50f1873a43c25b6cb6d09fa2daa92dc769162149661cb8ce89e7f0d9c79f525790c21c1e1c68706a28315448a08574a4ab0dcc389525386e20702928c18b2305382e0ac86ad1c163aaa927c5510aa62e9a926ce4310c1492e4308b1aa1770dc485d4eab865e3aaa924c01f002a03b279fcf3f03810ace0a482b2a48f14ac2938b06982715442a9854d182549162e583e2a48715442a98a68a0e741cc43050498c9e073c1a99048a1df0e3c8775241850a1f3a91fcce91a0a3c0467f40e5803e005407247b58f6a15da91ec5f50b5548ee68a84fd1a3532ae6c884fd1b2d28966558f011979110e2218a24a473145c28484c6a46f0dc40df51f7a3ee236291ac2ad0aed45068a0886aa46715448c2523186960d04172522f80c6220a910c2032441386e1be826f1c3609ca916c5470e4148ae1c8887ea45314a42958a50a44f0d4c1588c1ea1770dd466049c186fe2702073c0e7043242ec7b352258a56149c525477d86e21df216ac37d0432389416a82e2a4470d9c0e05221840e09ba515c5290a4a28aa31fc5c90c7d0ace24f82b284ef149c2928ace84c3098413b521fa4062b0a90ec5290a4a364290dc52b0a4e14945b542d586fa0b5290cc5270a4a28121aac55106a90bae37882eaa42f18ac31883e2829b0dfc73682e705ca080c0a65215a41626da8edca57147a1dfc530485397ca2ebc3bf8aec81ab035401742b38566214a0e8c55323b60742909c5290a56149c5b8449986961262908c5290a4e2b42907c983053e25fa782c5290a5614945c04df78c3a3c12028c0511bed48363d5877e944b171c512520b86ce0d941b48b26a41305b490347b58f6a074a903c55323b6074a902d1e114bd0c260c284f280fb01f403f8308a4072a7414f8a8aa3ff24d455b51fda28629ca8fdc5290a4e35fa6f1d06d1bc60d7a8fbc8290aed47a603e8075034d478652b829f14b147762a9838f23af15dc3da81d4a3931e5c0ea51c18a52149c2928da6a37f2e4c14f8b90a373154c1c791dca287450c53651ad8a9a13928a1c29f14d5398e468904d04960e94731511fa0b645a449a4161804200540b04ffd8d363ff2866c53f219930561c8838f18291dae0d581430ed6416a110c7c90442447c224478186ea1eac82881cf0f0202ec8a151aba0de1c528d1c18704660c3a8cdc1530391218e2a08862a1873144622831718b5005e00b90c2a32f172c35a51938c721a8c38d51918ace4722180c2a7072a0c028c7c1ab035a2bda8c6c53f098546063568fcc9bb70e0c6ed415d8a820e0c06e815c82ef0e5c0bb517b8ad24522840c3a5210143ae1cf90eaa1e70dec1cf90f2a2e70dec02542cf86c60b3a8b6c4db03a521c68f88870a2cb0da438a51618d6e1bca8aec6cf22b9457e36786d9233d457636c862c85ff09ec17f46818be21a026b9c395073a35ca8adc24306d61dea4abc63512ad453e1b78716a297067c0e4429d81e20a7282cc93518fd071e1c281c685970b2c82c4fff86da3ffc82d51478daa45228a1c61304e144f6070826ca2730cc41da5133870a18f47d68892a25f18cc7d6871aa24f0ae41854e9587223a5288ed0f70e51446e82688d11cc53ebe2ab855b1b6905de2ab8fae82e7184c3428716800f05dc0038172a2231a9444950bfa0b221dc09c90bea0f321dc35b9078a213416c8398810a1fb00541f150f786ea43da87dc689101943de46a88db136340344d850f58dba1bea879c74d21d70c9c1da404b8a7e012a7ffc1431ffd43a615b830ca1c323143d4836d20b20b0c43b50df87160e446b94ff384ba1fc241bc3bf07863fcc41b46378a8618da86ac6a50ded0a760b186b70c820a7231bc637219f1a8c38c50cd8d4a1c62861c015021d3d6e1d38f5aa17f1a1482950ab9faa3342806c37520191dae3d487ad0fe21f8c8e0413f827604fc3b5425784ae0cfa1f9c6d707e542a61198292a14b0adc1af509785721a6c24c5085833e103a840d04d11a239dc1a98e62a0ff1b740c584cb0f0a13da707c4791c1d41f67e9851721b941e634286f6a0ef01340d342cb859621da834c6a90df9416e1b68531028606fa82bc537028641da827c7ab207b1ff481cc38b076540d61ba85370f56414481a4e63873a398a49ac395126940d60e790710e2940ce3d581bea05b016c7d250158f5a1f8c166500d8f56414482c900b859221da180c16d0ab20c048a381d2a00b1f8c3dc500387420ed27ffd07f059d3ff635485aa9e0b14dc1ba8f05039d3eb6139826f00a63eb27b3c05300a20b8a32fcf670ff5197632e865e9ff31a9c37e4f83838a3e0a7fbcdef0e353fce015801d01c9146e1cb851b0f513fc62af839d03a53fb61ce851a9fcf067c7f347cf873a1f3a7f3cfb5009a0b8a7f0c64101e20a5a7ebc4971fa70f5484d4e959d2a1ca27e8c207040a0a527dfd1c3073a157c87a4fb785320a5403f910c9f6b0b8c7bb82229f5f1b0c3954fab85621aac34e88be9f431c3c87d4f13892e14f41ea84c285f70e5c2af86cb05f6074a761cf130f512ede3868bb6932b0e04353899482b715141bf815a941f0e9c7614a0b9416283c017415f8d5a15040af4f839eee40b41714e778abe0e7482688d11ced3de61d491be9eef0b8c2e682e682bf057c8294f738f7a0cfa7b7c25d0ef537be17285c91bdd3da646c872a9ecf23443654f638dae) (ReplayFast.packedGroup 6 0x1c3c3868203078200c477f8f5d0216172471e923d0b5600fc76a85d30bda3d841418881011b1004700403187821c3c3868203006217b42d585c90cce3dea018c1a3011a00c47b88479099d00c68d0888b112242441888031035200e42008e04835300c40d482230b9a3dd427c8f4a8353013404a8e04806346ec26780310351068e1018f031e0e172491e8ec510fa018c2008df0811b080c04691510b9248f4461408d911642440468f710216391401f8f4f236613e47be408d8baa0f04387851d0e1a0d74289850b0406068c2f88681233e17347ba84011c0a02347a541a39112044c0d183c106b61c341a4851306a2146410187850bea201c043923d233e087484c8273042a063c27a41a3834619a476c84010506025c70241a39dc60a0c04b84011c2d000e021870f06b61474386835d0a260d44285870b04063c5477b83c11e62068c0018f350b92467c91e86810ba617b476682951e823ce414191a1187a22241fa8113186e1b0c11640038c2619bc0d182030e1a1c3c0218f15078217b42d5821b1e620fb479e8ef70bfe222c448909106221f7474180030bb6175c7668f411f3e3a8c8d3819f1bf1000e79e8ef721223cc42d983b70a161c2428c8f2d098613e42558003079a31ec621861521f50fb60218f151e620f0477b870f0e1a080c2e690190b563a0c2e983ec83473bdc0218f151e6216cc2238203095a38d42678f350346424444584031e7a173491e88691d99100e3428402899f1c3c384863e895b014c11185cd02163cd422384039e7a3bdc28587090a323cb426184ab18c6308c30e8c7a822b16cc3ee81152122163c46941fda1da044c1dc81fd2002179c35e86c30eb6322430a8c6a87db42542568f2c87a33d2c0858402846f3dd40858e48834700fc87f4121885610b4032ce8d02163872021c70d0e12019402185d90242173480c8f450d6a0af416d81a30b6643948d88889111e39f487687ed046e3a4c3758e96846f17641f283b90e1e1c34289870b0a321adc26b887b09e2267c641899d07da39ec8808e8f0c8608dc18d41a382421734386870900ca40647a286b505b6010c2ec83e50e1e144c28c82031cfe3b940d184f31d3a01bc26c8f8910e6267c40b8ec50b560bb42f9917505f23c2a0d1c19907ca102a090c0430bb201941f2928502423c242fe888921da3e2474e81a3095e39fc0cb840a83473c2428c850b09860d241ab840b032e39fc0ce85871dc9048603280430bb20f94090840b03460f448d48889236243b47c4819d1cf10f462ec8e91236620148768f89033a3aba090c04300ca04842ec83d1095612b47068e91032e4394757888921da3e221e8c043250a019428c850b098617641f283490e120d5c4cc8c7b081601341e8819705ce089462185c9099e46c474844cf8bb20ee48d48689111622248d8875b21224a5474643d18e1631f43848c7b0bb20f9437f85130a3213cc63b84d709b213542678eaf1ba2438c853888b0dfa226484883cd0a6610443fa88d5230a1d5c62b404380ca0f94289850b0a323bfc1e884c31eca12ac20580430b7a065c2798ea909b231da2deceeb1eca0d241ab8e890b0f0b9c1648c4287a301941f2901908163bfc74484ad03323aa426c8f9d0b0e41ea021c5bd03463a24021880b213e067475484d91f8501963e68e191e8e3bec6e985b10bb21bfc871888b1112224484890ed06221f740328e85033e37f2032c5d9007245ac8d3895900ca0f442458555082214b44264e198f9a3d547a986eb1eb11f362f183e51df63d1c2d985f7111243b43e68e191d4921ee038887a8ca3015c3284f7d9efa406474748ab9e1601b42198e4c888f1474285844702161112453c459153d178610185cf247a3b542f087c8801b229c455875b0f1e003406352a19c1237ac1ad8351052a0a0c616529f8cce3caa94ec1951d01469e03091a6a5374404337529988e2103a91ec70f0e1a0f0491e52978cce385a7d8c52924d13db63338f6c9dbb4a2c2f68fb11db94a5630a83cca2df17ec8b79170a2633b5403191311ec1178694585ed1ec209542f0529387821a02948c033006a3872947cecd00e23c52946c5ed0cc14a2e387870d04060efc2e785aaa51316dc255842b07994a1e13c866091870f04387870d0406230c2d585d30bda439485e8f06a2a33dc48d08f02918717242e691510bb6230c76f5151a2a2438c7ba508f8bb2176c7644e679da2423c73352858b6616c4784528380e2017200fc01f084101a6034828100b94a063ab832d200501762ed805ca4ff157c1cd8fd50c963da63de8f68a4fb1ff43ff927b8f5641444149279910a21da1e9c0390b720f4a8cac4af1885440e4c5898f062e261a2f3c5e722051f06219803f0f82465293bc4fd08c549d63d58f1ca3ef15448fb9184a4e704e426452718a2e1424261526f8a1e161291ac551246949b629e84c2a4d70cc43ab86fca2d33c748b481d2a4d315441b483910aee21ac436887511a2414440091850e260ecc35b8685062a1be2914c2b106423f32912c52b244a48a42928a4f24cf18c4930526586f61d4438f51738e9a45ca931c3ad0e5d49863a490cca4bf0db40df525d87360d52774c3231dd1472e2a091caa1770d9c85d5193870a464a7d7c5511f5d3a661cd8e9887e30dfc1f8435986b200dc309834704e505a60d68168842b)) (q (ReplayFast.packedGroup 6 0x1f1a001c0010f92173c1df870f0e1a3f8c0018031a202387a001c0011fc61f2470f80011fc600c43e480030c6a3d2a001c0010b9e4a2c2f58fe300621f2401a8003007e406432886f8806b00047f187c906b60d248828a788007000400183ff1fc600c43e484af006a1d7c31a8f1f1dde3b648bc806c807f18d474640358c6a3dd2019c67722b2443c34b4003800200fc02e804300ba00042e780510ca240b416d803f2516174c3e48255077e1c3c38680331e4a3a042d88035000617e4764888d112244043ed83111e460a8c7fd821304f2398474f8303238900ce10180010b9e48f402e8edd0002017410185cf247a144c1df850b0e1e14741ae86810062018c019405d800200fc3e48255251637d42f68e011c1202447ca4051807e000494585cf077e1c3c28e835d0a260d442858357040601446fa8ded247a1a042f68deb0616384417b92a080a300fc00090130087178478d403f87ca0842019c033103645c2019c0010b9e00d4019810b00da3a3444186511ddd00ce00085cf00664a44328805c806311c4000928b0c2600fc01880431bea00043e4861306b60d2413983bf0b9e4a2c01f80311c0216bc02880b30ba61c2438583e500c237ac02f92830bd617ec13c8e11111221940fe8de501b63f02030c0010c2611c42e783bf0e1e1c3494d40519c0211c4387870d1bba01a494d8dea806300043e4861306b60d24139928b00c200c42f7805100ca398478d8ec90b5e01a2032c03100021f24309835b069209cc028928b0bd617bc2e9806508b2396c73a8e6b00e216bc2fd8889022643b48ac8e6680cb000494580310bd617bc3e4861306b60d24139806100a2048c0cc835106b60a4c28983570a32077427d831315760194453828114c62b5c0b68e9a80cb396c72a82fd1ce900c6309803080a30004816805b077e0d5c28c820300a101861ff800080a301d408b80b3221a42bc0bd8051026d017e6fa8e091bd6180c22b8283220e3fba01fc613007d017671e8e271c9a48bc715403f88e20004945803f008717b4337403f8116084201cc35b069209ca001c5db22dd0006000808b00c1000602180011bea010c0018ef31e3600fc78f80391c6210ac2388447024629d201cc5b30f82180401c8f23113e398201fc0431de616cc0018471088e042c2678e3104aa00fc2169009101242443c7888b101e398401c889f22c63c8a01cd08f060d00060018001007201747028df10216025c47a8dd880bb0f040018471088e1c3c38683570a32080c026807b00ca023404b8f710bda16ac2e68f7500ba390402f8e6f089e3b643c28279022a087c12a8f94822b0af408a819f1d190176032808d012e16cc00190092122222c03d85f70bb6017476c40978782000c387870d0406042c2e485ab0ba617b41838e44811b0f04387870d04063c0c78385c90bda16aa032c00308e2111c10180651e061724267923d04aa3b141418f9480cb175400185b30bee222c8489009012e46cc04682372032019204bc51d0a26142c28c83d0811b175400185b30bee222c84887dd09560f340cf8120807300041e0800308e2111c387835b0e1a0d441018f5d1dfe380408585c91c7a48f42d5842d1daa17b47b082950506029454e40018782000c387870d040600e403080011dfe3d842f685ab0b9a3d947a3928910161e740cc819f034a3aa47448eeb0592462a000c0011e0e080c386870f078217b42d585cd1e12142c28c8efb0986023476281a51dca455474e81971dca0d241ab8e7f1eee0b248ca408d84061c3438783c10bda16ac2e68efb1e1216bc03d8785100e09e4177808d234a0c1474e8f0b0bae19dc26d8f86811b01341a483571f2a095410f819f05cd0006000807b00bb080c91e85cd100e17d484c87d10a2614648d285a88003000c2158613078211c4223870f0e1a142c28c82030cde17b42d585cd00023b7c76884c30956318a000c5db0bda16bc387870b0bf6222c8488fe500024a1c02e4061a532000a02fc1170166444c0178147033204da01cc6130c82000c018c4710cdd000e021800300be00c40468f1a8063017c0218f1b00be025c7b08eff0072000c01885b907820d6c1a882030f8238f402991310f0a17d44038087247a0a6410a909905de173408d910d025613340c78f6503963aa47a3806102f245fc8b3409780be3db4001405f80be000c8098043012e100494b8e08812f4a7c791405f8006068c20080030baa00c42d7805f1fea37c202fc003006216bc3e081a32342222c44488912122044c18881a900be376401c91a721ce388404b827905061e147134097810a00e42ea80310c26080c04b8e270bea201c91e8f9f21320bbc2e688ab1c72133442d8e488353468444687db1116424400181a30baa00c42d7850b0e121c2c28c83cd07a6425421880911bc240642618c7b18fa187424082a124d231e202fd1a11116424402f8dfd236612ac6f090191c19024613c82830f0a37aa02fd1a111220c4444687db1116424400181a300621904384870b0072439c02f8a7f1502187453b864b0545017e1ad8351023645c4048829900be1e1472d41a380863bcc8d0888b1122424418881a31bea469c74f81a91e4a1f7494e41a9a0323a048d98f168347010c7798f17034646cc80c8e8083473bcc79287dd033e3a02018c04300623c7c3348f2a8063) (ReplayFast.packedGroup 6 0x14674c904b1fa901261908f9880730c54840401d80ba01b401c842b003a21ac024852b00c5012602e806d0092014490c8a2b08f2044a028c123077e0f148e5840080930074435805d00da00e42158062803b0f0408a805d00da014446892330d6e4134049904302c613dc01c801d024601242b6892503f607e2049c8d10072084404981791259084601c812312ee045402e806d00a2234491986b7078213dc2d38749033a1bea049c05d00da00e40918977012625bc292811500a210ac031897310da13f42e087ab063e258c822905b062a04e4108895e880f0ca48404051809224a201cc1df00a200e409184018126253a01cc0391352024c028c1e503d201b40288feb03be079446f81e500a2245448c81df03ca07a4203806d080204541c8835508ca21ac46885c110ea2004112831510da1eac35b905b11fe0bdc47c4459855e1fc2203c45900d90ed61d3818306423f1218fc52b08ca434c1124303a3720a148a0422586ce01a20c7c3a90e65039e1cf831e80570e8c203401d83e600740f7818e803b0c0c1bc859f003a00ac0f7863324ca1d4407381f30449039e1bc81f30656039c1da4225844a445226cc0d704d90ed67d183b489af121433944d58e7a3f1a18fc31f1f89133e2949254860707dc03681ef099e14a4295830324ca253a267c1f303de079c551847103ee01b446f88e30072154c49288df11de20dc218890a89871d5c37d44b187461cba256c76f0e2910f61ad843c895700041364459804a24a2227c0f11f7d063e0c78924889b46ac8e1403d823200f2223c0f1087f02ec094443d800209ba219c381235d10c68f2877e885b0dc413181c0885715442a9897c869300041ad834904dd101e1bd8f2e860b0ddc182440382da0ff2200c52b0a4a251a0fec737038d03a619481fc804b03a40248115076215bc012802b0882043c0ef8e710b4d03a608a873f00920ec42b781f90246169c49283870e3e03a21f6c57307a7209c43743d18496087e1d6821e879b434c1d943c38a9e0d5e239857686a30ddc1958ed2822b23ac0f9811486270ebc14d4309a09a24d2183c63123a90c1619683b4860714ac293894085fb00047d342f7874e232216dc63310310a86318881880a30f041e2805085070e14319871a846f0e1488b41138a86044a074c01d0056151c1c388190c6603a48a5422d81b22702111c1531bb508461588210843f196c14c421d8a8a03640e44213870e07220d1c37703450846353838105cd07f615883a91ec507ee38481b10a8e418a0d4d065037d068e158831f05cd065e1c88354831f00e446f417b90da4144408417983be0124471406380c615da093c3a91dd1048e01c893303da23aa090c6ad11c9046e35b9232822f43042b8411587820efc2028485120d044e1e183bf23a5043629d85630e761612085c6b50df902ce45180978f3203fa049c6a5077e0f148c640918aa60e543da408d86fa48a2045d0730efd01ee0ff82010ef501d61bb928080e314dc3fc87c6807300e402e806d8092247a02ec8eb07820efc241805c80bf3e342bc8f8e809301241e083bf024e1012024c3c1077e1214203403980c614dc02f803900920efc43687ab20a2073c3e380bb0c26019623c8448807300e4032886d0f5641440e784330f8d0196031853700bf15dc2a5806c8093018c29b80490aee152c02f404980720efc436804900c9017e1e083c50aee15342a88a09021a285201ccaa300c600e429b83bf011601d402f886d011a01c203ac07500f50236036857680eb2a8c23c84a10116018c01c853703721c441df854900ea01b42bb886d0f56414478e8877095e3bec77c906281172a8c031853703561c041e183bf0a0a152c03a857710d621b43d590511e3a073c43b87c70176184c226808b095212bc40f842914020f041df902b20461174333902881170efc2a580630a6e01d42bb886d00be01ee5518485122901d65518063007201c6242891e80db0f041e2854d0a9e154450d810d1441019602f8a04807301942c1857f007101961df90271dee3bd4032406987220eca032c57d0b02418a031c471154501861ba87ab20a208e40e7405f8f5641444d78f1c80bb029420340518ad20c22024c7ab20a23c74258887680871a1409c8e22807f02ec72f4039877e3c34788857b20c500ce024809280631acc91440038be2219a000c2030e1a1c3c00083bf0f92173c816928b057a000c01c8f2d007e3b9c01984a11fc63cc401883bf0e1e14741ae85130a163b3402183ff0d0237e43f48f4080873b3478a928f22f221f47a085eb1e7100ce01c80031e6200e40018f2d00024a2c0198f390bda17bc2f58f15251e1d947a04033807200cc000902d0f9219043568f931fc500ce01c800300024a2c2e98f3d21c6000c01c8001251640b415e8f2d1e7a16c40198f39111622a434b86771e8217c42f98f151efe3b3201fc00300723cb4000902d057a4a2c2e787c90a16146416d86511e7a131c7418fe3095e3cc42d88f93006717b42f785eb1e2a4a3c0198f40807300fc000902d007210f43568fe2807f000481680390f920d6c1a486ad1fc610fc139403980021f2401f85cf0ca2142c28c84c71fc610fc21e8038807f00043e4835b069200fc7f1843f03f500fe000902d06920d5c7e640038006000481685190a1608ba01ac37520ce))) (q (q (ReplayFast.packedGroup 6 0x1cdc30085af8d4a16ba32ec5270cba491c0f68a748cbb1494295865d161607b453c45838646160a35ec53d0d7919a63aa86688c5b1d54379450983663b1a21dc7390a1106de29f862c803b0eb40db401980320072018c38100610d6e1a6835a829b10ec0a6481b8c5226e23b5c3710ed5205e1ba90be8a170e9428542cb86da0b2a405c37f1f05160e1d28582901306b487842d582aa0b52402c34b244d15ce19185728fbb4a2c81046a1865e46022bcc32921e90d6e1ad857883271cfc0c946978ace17e4398465da4ce09aa013c37b0746009a26ac2b90d05009e39e802709a916fe3528e2e89b31cdc02543cd8d4a3ada172d0810ff50b8e1c382c78e721c7a13fd08115fd09ae294826b14fd09ee1d18743053509ae294852b03da2c42115c24b12ad04661e6857481431cec2df402d870a18f487c402981b63a8200dc97f005a00a44bf8207040602849108271208e0d841c28383131e261c05d892f0c7e09ac1c6822b01b6006c4d281ab017608141018701039e1ea43d988cf10ee0b0416387f104f609f408c8f96845718fc49782031242246c34b822b11f509ae31f892f0406274c13589ce814300a44bf898f0c26081c101863311ce1364497863f0142274c4e78e5f017609b41be898704d71a5c11589c2814318cc101820709b226941c6892f06ce06ac309820504061c043e38035118a233418a877705c63c744c382bf058a1fc413d827f1fba198c7ed402992fe00a40508903020a25941028207040609ac172826c84d7080c10384d91276197430980bb04d6397c44b89f68cbb04144b2820524420b961a08ecf051227ea050c97f005b07cc0f780a0805325fc102820311ce041401486a1051219740168315134a254c17289ab0fba43dc3b7402d86ce080c1d987fd0f022692014c203040e008e26c892e8037006c011802d00523cfc3fc852b14151a5e1b3869689b30e0c26c47d18fa226da227c205040e0a541498641089d1c1638287ce8ff314d479f475f8d6e0c02167c317054e0b3a144c205040e0a22350c385112d132e2b1873287530ca483f430b89fa481a144c3ad0ebd08ae102822b04bb0ca4265422b840a082411586d707520ca4185422b9356261c497822b0cba43dc609870106ce06ac10282070412080c91987290d6e1fe43fd87fd209a1eac828900d208a073c16587990f8e0b0c05d87f106520974185830f0d423f3c1a0816304da0a248218ba88ff343dc91986b706ce08141d98315201a0c3c3db81632086254a115c20504120ca411547e9a38e16123eec7810f6d0b964c3897f05c70df4104820305ca010c17147d38ac6473a3e8c7fb0f9b4134468876e8f830c5c3dac369136a1c4a3ccc5291d791e5e7af83b28f1f0d9c3b2476f8f9e3f848e147658aa614ac1d98f3f0ff61ffc05d904d105207542bb80f108e204a23afc65b05291d6e2948574820b081410383ab02091bfe2a887288427151c109465f8cbe0892371c8d10fe209fc39446bd88f22722082c10505251ace0f988e681430de400d8207040600a405092208d43081410488c08d2f0c5c340c781207919a62408672838b3f4c0e290dc8cbb0e3c1c889788ca30a9c82b463f83ea239a265c18b099518b635290528c1b159c8a346058aa6157c2ae8dbc8c031b4c366842b24c10c0618b83008a13188428487330a0a144484983450c2114261a0834d2126142430844bd8ae212f2012c3a504960a640d8838306be0adc15c8025019a037401741b78cb61cd201ec1b5036e00bc01e91ee8bfb298c2398a60887b0a647e88108824b0ac4036870d000210f409282e48bf71e5c0e945cf856240ea2dcc7010a5e1fd2210c5cf0f51009e2dc873080431534210401d804e008400e45f98dc61b7c0bc4025849600922f3c24b213a0096149906b004a09b2059c0b30c9906a61b381a9044917863d59051217d176e09c92748baf159c39645d58f56414478e905f0e25173e8268fd48b7f158c29d87310b721cca2dec0a3013a00ba286c71d0a0a1434398906d037516ee1c086a71fed168e2d083230562168c2ce850a8b7317ac849860b03f516d630585ed02f112ee33f84bb0d6916ce09882f1055e1e840ba45b18c0a02bc212845508ea1f4c4194249835a413440f87f103aa02bc302842508aa1e2412445af809649841a18341218a1cbc32b842a8b571b5c85c44218a4a15d21e7cf1d079e073a02ac05508860f8c2e58720829b183405a8420803b00740a645a9803a39b22d3c01d1bc5167e00e8ffc8b1f00748ae4587803a457a2c1c01d1f55160600e865c82130074084457f803a377a2bcc01d1a0d064e00e81928ae700747584571803a26ea10ac01d042906ee00e81ba8a3b00742df4125803a049228cc01d233d142e00e88be89f7007444344f9803a22da0abc01d02ad12b600e91f2885700748f54401803a41021e2c01d0c590f0600e86a08193007406443bf803a442a18fc01d2201084600e90d683f700748644179803a16aa017c01d005d048e2b386d50e5900360068696808316d44568040822b14a42a884ac822741bc36540d5862e40e2049cca3168a031469b407da41e263a036c01d074a092c158905d1c5206dc1ac8f67005e01f4854406386a60d14171405b80b61f2442b8fa480bb007406580d4804b00742e485ba803b017403680250039) (ReplayFast.packedGroup 6 0x3f52437c7b71fa921a62b4912c83bb04240ee486795a211cc56c434384960d0c15b826f20d6014c017485b8f8e1c542998a4a909b37146e78b8d221235320dac1b515d120de82688d10e091f461258fac8f9b1ce48ea46b387760ef43fa469787aa14f40a991cb21b6126c06785af081d18fe29e8e2310ee04e44668eed21b5180623c840e8bf315442a98c0c8b7b192c43f44b18e8612c2280c50110b222ea00dc01b0c01063600d818c804f006c01345bb80361a5a2dac01b10b512f600d84bc8b5f006c2de45a3803616ba2cfc01b0b69163e00d85f88143006c05045878036168a036c01b00d9017600d805c8007006c00145838036167a2c0c01b252515ce00d858e8ae3006c2c3451d8036160a28cc01b0b01042600d81088327006c0c9450b803615ca27dc01b0ae106ee00d81ba89f3006c28e44ad80361462227c01b0a1510ae00d84fa8803006c27c41578036055a1e2c01b09590f0600d842a8513006c200421180360f12104c01b0781032600d80c8840f006c4334205803608420fdc01b03f505e600d8178805f006c01742038c26391a082c15900fb1af428b8fd28047158484c401b80361acc41b81048037006c359898e803701f44738953040a08241d88023040626ac00d829f04aa260c3e8844f062a0e9488187490b75080e00d829f0512260a011c20704060d941b3802312fd01f603e81ed11cd01f64a986b3131e2694102892f0c7e14dc4d081f9106e25fc03e884d053e098c4c19165051223143e689aa909b0e3c29b883712fe022c4c9847f0aa60da40e087a9209a075407881ea80fb263c1c78537106e25fc1b48701035a081410480bb0382397c79f87a9062a4134821816304b601f488c87f105e2262a41bc255003504164bf898f053e239c08289828fbb0cbc2dd4515869e145439947958a7212042c2475991a241342af875903a5132e1d684ca8ec341344688ff10eb3454c365465d8ce6182c33a45a98e963eea17ec2190b5101e603c804d0b9a0bf22f3c12d00ce1d622f2c067014e1d822f0c6d105720c32205c585034222e21e8c6a50e921bca18fc5330822140a135c3872459092617c8174836b2be44088af2831b06d40648358824b0e442a8911c804b07941d291ef04960a4c11985e1063e06341ac835f06f2009484e86410816095413c812517322c1410f8c5f1d0e317462f858918b20e742af8537132226340b1816b02ce0c3435b872b11aa23643d587bd1052073c78e87cf014e00ec3ae87590f2a1e2c0fa80ff018e0d5c62d4125874a47bc0c6909d0c82102c2f3812507a232242f2826b245611c40f5c0a502510496125821f035a0e948f7824b052608cc2f0831f031a0d641af8361004a4274320840b024a2c4c2af8e87238639dc0b188d511b2231418687bd0d6e1b743e78b0d03d61c04135922b032e21ec38a4125874a47bc1258293213a049411985e10c8209241c782ef1d0e470c73b88d921ee1ea43fd87bd130a26240e78f1d044a1f3c053812d00760c6c0338fde84930e948f7824b052608cc2f0831f031a0d641af8361213a049411a8c490b12320c8848c7d06b2095413c865503ea167c6438249027213243ee82710a32198c80342498ab214dc380838f1c4645a40df87a90f561ecc3fe886d119e0ecc2bb84630f8e0b0426982488bcf0e948f7824b052608cc18f8025213a0494571824b172a0e948f7840b174a0a4c11985e1213a19041e88ba7072243dc39485890aae2e822f2c1f51909099e8168448831b0e9484e824b043e47bc14982330bc20c7c06481b506be0de41b080db01760094320840b0bce06345828b0716262c241c885330ab61ca446c882906ae07ae0fa8b0e831b092c1d291ef08164274320829304660c7c01280bb01b6178406481b506be0d841bc821f0bce099c29b81cf0f021ea446a886d03d606342f28c6a83d719742ad90810aa22e740f58c708cbb31d42ae854f174e07ac64345e5831a31d41ab85e4831b0e9484087250e521adc1c8830d031a2e622f3cc5d18d22c446448c730a6a07041c88ec2863f0e94386909d0e1e092c149831f0c5e0d222f0c3a506860adc15c80c90bcd102e1d2824b052608cc3848385081603240da90a488170e1438483a504960d6485a85e6824b0df4092419d89ee06742054031906e31ac2f08c4d06521974634803111a248cc35b874921a900c632e8c690bc231340188c3f06c60f3458386a50f521fec4db904502720b1416484c9205a1d2480b465d8bc23134194883718d61c0c32e8553035a2134632886f0d0a21a443588c50aee15d48b286f90d6e1b2c409912b11aa21ee2d8887389a61fd2434cc6b071e154c82688d103aa470c142886890df3af4462870710d34204618484d8bc23134194883718d619741d486dd0df2420434288c51d79178641b8c6b0cba3c04632884d1c5e2c1c43485e118d121a624b853f036e08bc09c8c3f062e06a22f0c83718d63c04632865d109a38bc58383671c86459430985e1136e0c5c7f68c3f0f52048475581c10f9202ec630885700a230c22f0c4970ff61ff43d785050bc1213634286ad0d4a30fc63483631c863af241bc993071e154c41b8c6906d21cfc42d8c4d109a17ec18a8317187e219635686fc90b71cfc71b83290dae194c32b859f0ded21360b1816d0c1a319241bc9930c03)) (q (ReplayFast.packedGroup 6 0x20c651984fd14591a5e23c8696866b0ef41dd81ad215a0cd20f0c1df004e078441881ad104d20c62a885290e020ef41dd87f511aa209c19ac39d106107860f085510a521c041de83bb12e206b41ce881f0fea21ac46a87b70aee1ca419a87ce904307b4183c91709fa244a124c97109fa25b20f1c9f109fa27ba0f0c4cd03da07bc0ef81e10aa214a4380801100120ef41dd891311c224140d6839d10fa0c1c1b480590fea22f446a9187049248ca0f0c5510a521c041de83bb1c5e1a144708905035a455c75e4059877a0eec0d687f5112d009e01381e103c601640f685290e06132c45b433588b6286202cc059004e09ae0f781ed120901660f181e1004e0cd40ef81ed00b2245c1358153122509ae49181b7122501662a887030a4a09ac02c897112ea0c5421a41e383c6009a21ac749078a1b6437d43078abe06b41de83bb104616e43fe41e38142211a0f0c027066a0284183843503c222b40f18a2f04f627ca0f1c7010a5220844f884cb03c520862948701077a0ee41dd85670daa09ec39f91cd02460a3c4f589c50c82259c2a780fb035a208423748ad946209ec4fc41e183c222ae518873b8daa159c0508a3507720eec39f91cd02460a3c50f89d50e7619044ba854f01f611bc82a81d483c302840f0884783da24720f0c8ad03c22064413c1ed11c1206636a852c83c325c40f089168e7b153c50c452d8e7e0a3a21ac335004e0c1c21a8a3a89970ef41dd81ad0aa6205221ac0a1146e22b40ef897a860f1d2421a91d5060e18c45094307886a132c1838a0689970e1c02587c523aa132c163805489971a642e283b70772048c2cf9022886b108c05083b7077a0eec40c83cd1d6e0f143a4861300aa14b4342873d0966211c4138435099628bc1f68a368e7b288c1f68a2c899711c423991e314310fb632b8122804f02844a583ed11ba02844a580270aa223244554027866a2524050894b077a0eec4a88567118624ac0d68553099624f401388b9129a1cf47ab88149173254419a89490ace132c49e80270142252c461892b0aa622e2013c0a11296148c29480271299132e050894b12a2230c49583351292159c456894d0e72473449b89430142252c456894d066a252407d84cb237211cc292893f05122512456c553115912d61d78fe8866b0cd4050894b0a9a22fc25a88c912a222e44a6826b11a71cdc7ab48c98e0609aa461c1e511b922fe19a88dd1157079449544b5866a02844a583ed8a4a2514293893f0a52499c4a64335814207b448e88ab03da153419a83b70776242429388bf096a0fb410944b58a4e0edc1de813902a612d448948bf88e6243a19ac923117e0cd42a688b9116d230619884c2917f02842948533141914b605088bf144e14b450648bf8a4a149c50148b98e0209aa455c1ed054222ac45bc1df11c122ae19a8923035a153445548ad835a22ae1dd83bd0e0214a43fa833b90da1d6a19ac0a1123909ae1de83bb035a205202cc3bd077615d402c886b066e0cd440f4059877a0eec08c833b067a205202ac3870a8e0154109805900ee0f8c2e3826a87db02ec1f68436914f0ef41dc91ad211a00820f1c1e312e1228e0d58703077a0eec29b87f5103a235446690790e4d132e1cc84ca9133470c22d87ce8f473c7429b87a2898b055c01783e10989222e338884b8d3210aa418c87d0e9f136c365473b871a0e3c4ae463f946626544ee44cb81f6212a241c6dd12c102860fa80a088ef0ac4507403f87aa18fc34288f124e2184c01f90dc838b04e405d907c814302840f488e0821b1a1438a861311e102860e283b907761d3c086873b08e211dc2418909121e157441888f3075a132c0508641070e0e1423388dd11da4834416484b87720eec2ae90a303a91d3e3a781f5124d1d3e0e2874f1096222c23b84831211223635b83d0911707d40e2853b0b0a1444425855f0e0606b41de83bb12121c7c31883870702384c46e88f71226416c29887a2909707142af8703035a0ef41dd81f5226e23b442585350f461dfa440c77f137d21f60d683bd0776140c3df81d290470da44db45019fe2074c1c789fc838b22340fa85010e8a243c0e287d311e51406411888d111607c40fa88810ade249c43e838f0e0206b41de83bb0fea140446a87b722da4612280c3690e0206b41de83bb0fea140444b488b8aba222a44bc38f0b2e164446a87b70ffa1b2c0e9917d136d208e411888d83ea248a411c823109707d40f888dc9047212c411888b0a7214dc38081ad077a0eec2ae8503103a1ecc46681f5102e245a411c823111707d4487482383ea14dc0d683bd07761c042ae85030f66208c42283b71226416c25988f70d0a0cbc444c7550df9221e05281a69107107c0ab488183ee07d4482487b8ac61d042c2484b8ab206b41de83bb03ea07c4425887b124616e429b8533128a24fc1ea83b70eaa40aa43dc3bd07761fd43808922909707d42ac83bd07721edc425893509ca1adc47e887b03e207d4491887d8a6e237243dc1f512460ca40d683bd07761c0440e88cd0df21a1443b8ebd10f5213e1de83b902da139c42787bf126921ee0f881f7127921be0f68926838b12041dd81ad10de15741de87010fea14cc29b85230b7203ec1dc85850a1e14442b18fd50f761dd4237864b142625440e28a2c9063157407d83b9077611c423488310f7e) (ReplayFast.packedGroup 6 0x78e004802703560eec1de88270a56154c40e88cd034600343428877115a02820d1c0270356209c2a9852b07760ef428187b3001204e43d1925f02b22782006c027104e14ac2a983bb077a06ac28187bf01420024264800d06660d9c1b6837510fa27e44f081630346279c49a8a310656125c2b381a707fe13ca006c4c9004e06ac1dd83bd104e14ac2a9881d119a002400686130f8e078c1ea8a1083c7009c0d583bb077a209c2958553103a233430987c70d6621b400481e2801b009c413852b0aa60eec1de81ab0a061ecc0e080bb24721acc436857708e2207446684a1001242cc00687c7090728440f1c357143d003601388270a56154c1dd83bd0356140c3d981c10d6621b42bb8009085e284400289e903e62422002c02703560eec1de88270a56154c40e88cd10ee1acc43685770a061ecc0e0842f037e20042cc8597000a16442c58595071e00341d940a18012209c2a98059004e14ac0d583bd077628ec38083750f46140c40e86b302721ecc466886d038221dc38a8577017608e434288850c2611c45098ec1145900462b384970a7e1c2438c90930d5e0d041a385bb0c1e1cca004c749104e154c013852b035600241dd83bd0a061ecc40087bf002202840f188e306230d9c1c783b32086411418a824982c604e444341e383e60282004c009014300440e58027037202840fc827b00b2249a008c827002209240f180110492120c0e58027037202841d881f9011f12cc39b8009814a38540048005011e0c4444885910b1617dc7b544838a02120c00888270492154c013852b03560ef41dd85030f7e2004349838f20860ecc0b18315110e0c1a349c827002209240f14501802209242598737004e0db446144838022209c12484b30e6e009c241836703c7078c0f98306890704e44138553004e14ac0d583bd077606fc3d48483103d12ce02c8831104d120e0cf8e1520263daa124c8270aa60164013852b03560ef41dd91730492140c3df88010f660edc4fe850106ce0e3c1d9904502c60c5409c8887124d0ede352853f004e209c295873709b243341a08361037e04e426484c70b8e143c39887330c1606ea124c249059301644d642498d4a12843888597076e0024002858b07721cdc7878f291f021a4c4578787011e0ffc70a4011904e0164013852b0996092400884a1004e209c29584cb0aa615d443588490e2201642cb83bd0b22162c1dc884f235a1b1445988a90d261a947a84011804e209c29584cb066e154c2ba886d0f5606fc421886b10921c4402c8597077a16441dc82c9109e46b436288b30f3622a4008905b11a628b2008c027104e14ac2cb83b7002200141de858b028a1a5425942c980b209264698a3280b301640f387a705920ef41dd8827004e47b446a852b0e0606ac2a888150d6e1b2c3938249072e120a3d3c8c100b11bde35b84c2859301644138551004e14ac1de83bb23da21b42bb84710e0606ac40e88cd11ca1ecc8b982c9037e070409c80bb0dee21dc38a82390d0a184c91c87a72166079c4b547a7804e209c2a88059066245cc37b839d0eae228a37bc8df00b10b2602c91730662009c41383bd077615448f688d506660db41ba872713c21adc35687570ded0036164842d00190cd63a486fa80b323a44758955104e0ef41dd802723da2354919852b0e0606ac2a8881506ce0cd444b87a700b123ae4138551004e14ac1de83bb23da21b42bb87b711aa259c8e187cf08b627aa474c1e511d1239e29f82050e3123860f988e091cb009c413852b03560ef41dd87030aa2140a440c0271102281a471c027104e14ac1dd83bd0356207c3d488e3004e209c295885f036e275c09c925e91c727bc82d88c913ad237e0f9892282e342641fd808102e1237636b8f790a1e237489191210cae194c1e090cf02f1237615c8fd8919337cc10b86a7065e0f0436c86f68d071c244ca821707021a9c28385050c56188428681bb06961a0c39686570781230e46188bf13b5230e41384fd13ba22fe1978ff8916f06ec3984865865e2192437c3d10c561884423c6d90d9e05e2413c0a113451e8e01381ab077a0eec3d148218d0a173a3e6c7b320b51f16329843a8cff18e439042c7830a1832135c5571d29009e01380a1108e252a0b4c47b20f9009e0138930829b1bec2b990d882370f54300402782d2209c13588b7004e046c41083f50789046e0a688b7004e20841c885510e0607b40ef891311c214940d6887d0d66058c46a811b09ed0536437802702d222dc45f82c710420e1c2a381b10ace1f341fa87390c420f043e281fb093a19fc27a814d11850b1e1c382c700aa0edc1dc87392049230e0ca821281bf033c06f802e917f28ec45cca2909fa28c439dc73b115922de0b483cd104d0f4e1ab83d31005209e0f68922821f05c44348081016e042408741e18e7e0ebc14d8a1882d3078401381ed03de05a441389050aa61c0429481ad0d661edc1dd83bd103e231475e89270d0a38bc48b85b5126a23f2413c1df104d05a60ef81ed02d223842948701077a0eec0d68553103e21ac4848357121d05a60ef81ef03da238418385530e0214a40d686b30f6e0eec1de881f118a1fec2cb8009099a24144898369071e410c41191651022075447b85b302d2394c12d88ec912f004400483bd077606b41c7881f10fa1fec0ba82f90765))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12945588317157920fe532881114b50cde2a89211158609d4466882906ae2b12156c5510106484415683371d16051c283850501c6058c3678ad114ce2b643d7886b06ad1b3e3678a6114c611cc7d8433782a20cdc197855124221adc4239233049e235446c9051105220fc427cad106ae2b6241fc2b302a20e0c3cc91650d0a184c7128273019a16f63fc85af034d0ab604192110362297c156850b07710ab604182ad0d6e3a2c0a380e302c6297c5618ab7158a11cc0484397860e2a92175cac3158a0bac54d84730b790ab62a88ac3156e2b141cb82ad06ad20ee567847315a91b3e1c8855106d23fc42fd87b70c770c548288efd0f3109d65638ac910222aaa115c54f15b506561aa8197072e2ada0a3c38302a20acc41d40e38a0e3e42044c21b1bfe09d2041c22b1bb6038c0a781470c720fdc071822b1bb6053c0a38639032a067c27b80890be64944367862901060e0c83546298c7618a40bc46398c7200ba377c5290a4a2b72115c1df04560442204c3e31fc6171c20442d38dd61bbc173400180020b4a175c39b24b1018e136835305d6018a0eec3ab03b920f61fb84048c4f45ec31390d0903747c440d43df892e160c42383df24d918e61df90c68c4f18e43138846831741344688ff10d96058c35b84f7100e1dba024c18b009103561b180d48ff306243fc483b8392037606680dc906335fc6bc88111a5120be125826c8f6b0c5c34787b4904f125c29e822e901b196c6f347f982fe00ba1dcca9b07322b1407d83b88fcf0c5c53843b995362b2c56183b915891f9635b81bc8f4f13ec0de44b18376195c25847a38e920e1431987d1050510ee32d843b239a14140de86d30d9a1d9c1e090ce8f37464c0dd40e59c1e1af403e80e511051d9e0dd926281bb0374017475d82ea0bb400947478c72189c0bc474386d240344db45e58b6e179239ec36d03811cee3a191388e63184c739470d88fa3962384c4af037d1b167ea8d848d671cfc37e46af90b216622f2c5e522ed1a5619887572005183e2a9860e8d27162c2cc46838cb60eb41258fb710ad193e2948577210e218231fc7ab2091183e2a78bfe8c171db42cd45e78e1a42d22f2c7e50b35001600285e68bc700142f243cf800a0f3a09fc005027d03f600280fc80270014009459b800a20ea2ccc005107d165e002880c8b2b00142cd4591800a20f22c5c0050ecd1576002875c8a5b120443d405986f2016228dc52f0d1e453a286c3ab036618d41be824b114a215c5db834901c210ac714843c8a0310142f889ca899718d470744b38c8e1c942f1846689071d5c182446b8cb638dc6b3410d821a1c4a1dec2b10c9d0eee2ae8db4868718d486c430d8756060c19485e1046a0c3425683428773192c239882e85ff1edc3dc877b0fce0bfa1dbc55108e610447ea80fb0c9611aa19bc32f1c750bee29482fa866714a408a820322810c1e239864b245503be43687ab20a203ba17dc8610593421c1ab426f873a1c0c0d6904d11a20bec3f841e184de40b426441718a6e1ea446280ef885a1f1a073c535073a1fe428d922281430d0473b408f8f6e23543658ff10d6e058c07340598eae43aa013c739046d003629e805d07c2436a004c5f102e100161648005103200340048827011e028435b8059004e27bc18389f080b3209c4f1830713c9009e013836701de028435b800d00b2209c81c831703c20c1c4ed81a314510c1e27e88a683c303bc51889dd03471cdc34140ef801a001441381e1004e0dd438088270a5606ac1de83bb103e1ea443588c510ee22144cd40a18a5a0012047c3f300090036047801b0019023e01388270a5606ac1de83bb0e020dd404780a101de068c2a6881f03c71ea443588c5039e08e42bb41a3800a079448b40a1904e028401383750e02209c29581ab077a0eec40f87a30f5221ac4628139039e15dc43b8715017611c434286131d8103be3808005004e209c29581ab077a0eec503854d103e1e8c462813910ee1a1426483db0325023e163800480b31ffc41487fd0f561fec0028027104e14ac0d583bd0776068c0f183330e6e0c4c02c854d08c6207c047830680b3001439b831301de0ebc385800900b2209c0138a2313e2416c82289dd0c7e04e419786a7042e0e042a182e90c16143410d888086670024013882713f228a493b88aa83c71fec0028027104e14ac0d583bd07761c0440f81e18a9a153c0f041a38ffa1eac3fd8005004e209c29581ab077a0eec16383b7001a1c0440f80a18a9a1cf2006c00503ca248a002c00512a9002600281e711c1001601388270a56001426587010012269a002c0a1104e154c013852b03560ef41dd800d03461c041ba8503103a1acc3df87b3119a21b40e088770e2a15dc05d8239110a184c0028471140627bc72c8747142e47347ea89cc8347003405080091172209a006c00d0e02068c0048a310e7602820d1c00d066e1c0400488270aa6009c29581a30f6e41343d5886b038206fc2bb80bb027211c483e8482834700343808009104e133419e80a10aa60ee40e9893502c6136c4f383290dae0c3c8ce8f26801b028400488270aa6009c29581ab077a0eec281881d0f7e23340d1800d0d0a21dc0f189350b6a279a0f1c02703560eec1de88270a56154c40e88cd0346003434288770a061efc05080091462078c82181630c19) (ReplayFast.packedGroup 6 0x18c1598185065e0a941be83f701c20efc01781db049a034420f80010592422a070c2b306fa3fa427a834d20c1018e1be821901c205540314289849e3ab2044c56f010607e404482890085086e041856f03f2005c02141d995a611cc56d40b78be21032044c56f010607e40c28043056615a419781d900863a9c2b78083043648940448471016e3ec4540408980860cbc04486fb0ae219d205bcad915a20e5c5704089808615bc04181f9030a0cbc10d8ea70a9237cc152922506fa022427b86f9058e0fd434286ab10ce12b40bc83690f32093c46682730eee20a405d81c1149a0f0c5254089865e0acc2b4837d0dd638941698fe922261024044883d080a211c01784eb0e1e02dc29042d38dd60cbc1a5923105a63f8c84242c7810615bc021832f03f237cc0c2922509ee1be48ef83f50d5612b40bc824f0c2219049158a8083b3092c1d581dd1fd2055477081d8843720640fc410f892e13c40429148800714f424b800303f1005e24b9129030a21a42f882b306fa12d41d786df002e020412683bf021e086c1e98178800706cc2b4881b092e05640c29129213646640018868855b1b5439f86f285130564090832f030a0b2443441c787220e2c5f141af85fa09b20c8c3ab04960acc19781851fd204240aa8ee1034d010e041922503222aac5248ac506da071c563804310d621b43d5905124be070409c8fd7158602fc5628ac308e61044555813b027220ac4688ac70a9e06ac48084cd036e2b2415687010f8e1a24346881f0c2a1f7c0d78599027e12cc1f58acb058e206407c8a5e8087153c1ab8ac300860a2456441c78a9e442482d8ac90f5621b41ab881d15850646041856f03f206441ff81c6858f153c208847308d1071e20c81c714ee064424b8083244a47d4222886d10ea200406a82c6888b153c1ab857708e2111424e8ad0888b153c2ba8357092e47d40d5836309420954266870100862ae41c582a7062e035440c90f71e7e1fec56984ff0fe2049474c8855015218243b64419838e29dc2a78191092e020c91283ff23ea294452387c101aa1a143ff8f1310520d5c52541c7810615bc0fc8083148a29dc0c883ff1566010c556847310323ec455a4191810615bc0fc8419010611b42a79225088a127c2d8886b10da21d441587ab1002488c822905b01aa02ec09c8abd038e06442398ace8b63127c041846d083211142a7922506ae16c482d87ab0ffa03543a4881d0af22ae22d8c81d159d127e041846d0832111491288190ca216c443688750f56200482d849f044916c61c8854f06ae15dc23885b12212416c56887a911a23acc39445b195ba2b3c7598124888b489440c8a53088a1e8c40e8a43060e292a222d225149e20645298a510d1e3ec43e0847108e6291c0c28a4b0dba0ca48ef863508891066331808308da489420c8ab310062ad43d1881d152e0c1c5564419810629140d58ab108da153c91282550e0216c443687ab20a2488c8228ebd22ca050434584a90fea104420b8419018e1e4444d861e8b63153c1b383570aee2ab42388819156a0e447c986410e5223543d59051110a3af2236caaf149a2b54884905b15b21eac3fe80d5157611b436e8adb044a0c5419a449d8c6a15a40d9849711e20f5429e881b23c6160a021cf1300863f5a236c5670e6e3de21ffc385030a189a0c8c6dd074e3d6c0c891f5230603c48ef80e3093a0f941fa85890b6211b43a3817906a6190430841c7830a18f40e388930dd61bc489484f7034e0ffc73942c7957e0b1c8068225158121f6294852b16c921ee295852516bd218e82d8d2a87bf45ec36c83de90b3364c69a905b16cd20fe6a78dc720b62e3a40ec749038d200e39b83128fcf18cc930473590da21d440087428d9f1edc82687fb0e8511160c2912901c61be424e9197088919463288ade8cff292482d8aaa8cc715bc04181f88ca3294c55a910915c118e61b1905b062e413a2d8c3850d4619fa2b5c3170ca113d631c80d1005d127e8068adc88ef41340a7435f8aa6153c531414f95363f54562411f870600bc06e814f0391020e041873f0daa3a2c08f829183361bea0a3c7e714dd04d62a991d6823f077c36a85670e160e0c0d880e309ea477c0a3849d093e03740e4814f005e0efc05c811f02221cd41af829104ba04d21d7c3af0c4a18bc2c785bb0cc615aa1e9c6530c21020e16d8082866f02ec4014265a1022a920c0c39110d6060443a4195864611da041c08324220e0c0ca854102ba057c43181df02a638bc0e483c724861a1405d80cd0ff20ab41e98ebd066e23341328ad287a7484456883d315b10cde1c883691d7a231446788d1100248cc1d986b7062a13dc164c3ff034d0ab69088ac915562b0c562836f05921c4a132c82906ae2b6a0caca81010609540ef82ad14fe484419b881d072215440ca83290b621be43428ebd118a2334383904d11a220a484087cf0e5209942bb45b194c2298c164883e832b484419b881d2422065442c83690722154436785b11c860be435d86c10f3245941d98e950b6e1fec301904d04de1f3c0ff828b015a182a2d8cab9157a2aa455d82c9102106562d8819490b3299452e87b514b5207635b86dd032a48cc46d88010b622acc06a8abe8b63154491988d9105215dc46d880111aa41441c8870306d21e648b283b3107e06b440985b1103a)) (q (ReplayFast.packedGroup 6 0x2c9400881e51771004600881a3194900460418cdd0022335c82d87a9209a42aa008c7c50e720042041c301223e1adc2d18cd68023004404185bb0b1e1a7c24c42058f8a1ce447382050c5611b41e042cd83ca0a7c5dc42098f8a1ce410491230dca0f4a009c7ed0025095e29a80c524a61eb43f18777062e0a9c12b82cc81330264017489b8292055401744fb82c63bc2008c497002111b627d8fb8828b11b40a2489783fe08043f844df89be11ba226c53308991dc63b8801291271fdc46244278472109c8ab47f78aaa47423e5c7eb06351e9e32d81bd0da6307a3a3c73f1ef1157e2af81ad0e061d1c3d745d58a72131a0bbc1771269147e317867489270dd42ea44918f7e0c7a234c8370f510f9e27d851e80731dfc3d4839100721df20b9c1730f6d030e3db87bb0f5641443fa87750e7a453c2488493018602fc21786190c2a0f9c234477986ca4932370c7390f4d1a4e74a840911a90fe629a9222831b063400a824b069e06343e5913a80d717b41fc85f500d60a5a1e7c12d079d1a0e1c890f723861d0c3db9240897b14a48b242098e721f1410483e98b3a0fa21e9c6e109f60f041e943e98cae12f21f3c3e707d21a4a2d0ccf91d3235da2c8cb31053e2c721dec703073649743fb86b90d7e1642141c323077908de3e282370506464c2d085050d0508ee3bc82ce824f4484093823b01d112d625a8b5c91030de476947a78f8a196c3d3862b0cd90e061c086a7042e0c8c1588dee8f371e6c86641778f7a23640bb41738f5641440b9472d99be0a7c68d46838d321cb432b81788b4b1694341486f8e7e196c71b8e688b4f293c3bf8a8e8b4b1c2c1d68e2904960df410f91450202063406485a50b4d0646239819090d330f414f8c288a132ef414f8bcc89570df412584ab0a11216e3428798907b3aec55242e786a60d1417345918ee2164240dc307155d200e544877f14911f7e435886d11a241442e08a8710c22afa3d1c86114a11e762398b328f370f44315862108011e5e2a6854f1b710d760b883691c8609bc12d87c680db142c1ae806c8f231d34219476d862a401a008c53f23f200422c1c6410caa1cac2c191608e8f122440f45e786ca0d8c542435995b20d6452640d78cb219ca044c3a503620e0c12580d720d602242f384ad08563992390c101020600ba38dcf8509d91bc658c886116ad01b6191806c893f127c5b341e386ea149c0f1427385ba2eca0b9c37522d2073c09c80bb05ce05cc13946df8f52416a193c6dd064e130a358cae110c22a52340c54f21120b722f7c54f0aa23012196c62f152108ee2f7823a860b1d441bd86a7042e3a9c182832d069637ba33bca4d0efe2a32331ca53018a2a521abc54f05b90c1e2938306863f1c0418f42dd8a4e0d5a041c7390105000616e80008b431cdc3cd44b18b4212c231fc7491191008627e80208c7b1cfc43245a38e6e168a0e3c38f038d189e75387a288771cdc21d4609800629ea1f6c73f07d917ee39c88dc8b0f0e942c345d786ce1a0225dc5cb097517261b387968b630e3c2fd459986ea49f201ec34f007910f61d5843c80db0df40364571870a18cc39044f5871a0e441c78bcc89e7000c54544f18a520da408c44eb8a560d9c08c433386d20cca00bc73f002e048a25ac77f197108261c082090e39005e1f68653002d127e3bf8cc2893b21dc33b81cf0f8e030c05f86150c321a4a1e5cbe51b0201446bb43c987960f24349446d8f3a004a222c54f0aa62f9a0c8c3990321106659d88611629102618a82c687ff2cb406a8b2a87d7492c5b243d387021ac438d43c390de49821dcc4850ce9045e08b8e9886b3022c5464227959a18745464213958611cc56240579be61aac0bc4053844e015c02982128087482c021912485d742ec0e0400380060de417583a122721d5c00142a5949a11cc525409b854a299201bc03701360d621d7ca4300a22932169c27b05a50e5e5538a6901f62b6a189c86d058f414416342fd86f244e41a6912e85d70bac00181e705a50b261648aa685d709ec00142d394da29dc540805114a90b2656d8fd514d10b1e89a863e855b416c52942a594b6416c51e409b8c26026a136c5830de50936202840d009f013c922421b8312069a10cc7b7209a076e3d5905110d649e20cec3f5033a1bea085cc351876204461540e1a00e042a044c2730b9209b2041c7c50b1e05e432b85d680870dbc1b68b64802f160c15640038ade020c02180e10006198c0448ac3002e010c070885f1592020c5248375244a0df456281db0a9e0d5c565886b10da23443d590511d32073c42d90711535076e2b480e1002e473410d40e183b6038402141db802e022402180830ade3a9c5248a9b158e2b24562854f032a3a640ed8aca832b0dd40ca41db862607e20c8c0fb0269005e021801701c3020c2b7819103f1018e2b4818503b9005e044804306fa020c0318159244a005c56588270d5a173c17540178086018c041856f002e07e2031c08900861cfc0708a9b15962b14028806314bd065646a927b11b1038604180431d4e3c1439f808915960ee4175819514bd03461c5838d15310226041856f03f20344021824b06fa0614159856903ba086489e808881a3022431a856f0106010c0fc90d900c718d40c282b30ad2018c27985070a2e11e4206844b01a216ba031c6350ade) (ReplayFast.packedGroup 6 0xfb427e80210562102443690510f321a143f98a428bc704145c9415f86fa2f048ec8d050bc633f414386ad245248fc0af8827092e2cbc67c86298f5e078a2f1cd05153607b4597819523860df4294832f058e1edc43687cf0aee116c67d4313820a229c093832f17260c4c2f181ed0c7a1cfc02b88ad186a18a45968cf109fa1022314c38f0a5230dc30bc4fd2411178e197863d115a2a841f6c609071e14a427e920702da2a62189c37d065e2a6c0f68b2f0c7a1cfc02b8cfd062633fa19dd1df01c613dc22583f50c51049e70583ed114e04140938c2f0aa60cbc8fe85e30c2e324c68b8d111e0233bc15881ed166a05c482688d11cee410c365834109b60a0c19d4617871e0da42a981ad0a521c0430b8c95193613f424591b9240e04540cb9141102a019c30186bf015e228a30bc38f065e116468e80a50dda07b459b817106ba33c48ce875888b30e3c1b48553035a14a438084fd004213c4903886b10da05b40b3905106361e6425e87eb0d0e096c22c45e383da0ea42f18c931a2e2cd41ae8cee8bc70da42a985e31936322c58a81811c86166487787991fda1ea444245e390d22bfc1ae8c2c87db0414453812717822ea45e684f5240a0fb47058bc687db15441b4810512b614a41f68bc909fa04540cb84f10c36185c35c86bf0d86165c3e543ed8aa20da438081ed07522b9c5df81ab032a16640b89233044a0bcc45441278c7a0fb4093832f0bc61cfc02b88ad115630d2456c73f0dae1bea455c38f0a5230dc27e8021240e21b40b687ab20a2322c25e842d03da2cb2454c7f104b6096472f45e387da049c294873f00ae29ec2f184fd1541178e1c7920702c605b40748a98824f049c31e8cfc824f1cfc02b8cff004221ac8268935024e33a21f6cbc1240a0fb431e8bc687db2ea4294873f00ae2f24010886d0f56414425e81ed085a2b9a0e6c52b071e154c435886d209a1eac82181d50bc6411202bc32f07da0734091865300ad229e0c98c3a8bc7488c0a0813d0bc5217e59e8f01165910261be838f0aa614a42ba84eb081221b21e7c067079e06fa0b2c553209a23447f6904303aa470c79f81a902ca116c42f414580760512451c4610165222e29585251669085e1b89253017a06fc01d82168e8f159c3a3485f8076178a41ec16d01211e4623087f68a87150c3c8481b90da0082398c1cf0f8e02ec398410583ca079c0828a72821b04345af47eda0a204322f2c479007d0ef62a8852b0aea21b482891410e0606ac1ba81150e2601ec2f2412f87361c0c12183710a5606ac231914124ba0454435886d10ea1914361861b0fe21eac03d83bd025e06fa082c1e502091f7646a886d0b8249dc67747c5853e2c7a3aec29f19a51a9e2a8854f16f919865bb84fd16e918ee1b4855106fa441412786a70c82198437f8e950bd618ec46a469386ce15441be86a70c821a4c37f46a788fe3e4a1d3c7ab20a210b425e4381853e3282115c5510455068e14f8a8e820b04140d183811d4e2a5a1c0c10503463a9c3a4881d046e2ab440d8ab48347041438883a7152e20f41c081a30e9218fc91280d115322a9c42f8a7b0d862a8427e8354874f04143ae81938d4e0cbc3a486fc820b041454b914305ee0cbc0ef837d0c122a945218a9903261f1455342f786fa0cbc0d983a705620bdc7258e4f08011f162e082c711a904160828a6e8ed71b4484b4105a286064c53f810515010c4e1898020820b0cbc0ef922506fa1824082802109fa21b492e82c70d6e1b0c17b8a46820b077c0828a7906fa18242a686ad245229c453a8a3f0b8223440f1410594f218d40824193865e064c39f8e3e8ebb0a7c54247338e92150c219426788fe036c31a826700511cbe0d683950e0224d43db87ab0ef609640e741d78732075a38fc73f0cb619ca38cc485081d1c1629b870102e200d47f98f3e8ddb121420644c58a7a1312110c47f04411b9632186470b2d1a7e0be90e88c6f184c72c45bb874a39da2d1cdd72489163e399872f0a1e141437684c681a7034c4e341798bd605e2008c0110af318cc3a483b883f707ec2f9829687770eec6ce449991aa1edc3824011984a00441f481f307a6316a008c1f318b607cc0088c66856f150c3a486310e321a6438f83410c6e1f140dd8f4902f1052e15b814b227d11b6221812887d31d242a1863108fe18dc4458718840b1ce43e283e904090f4e14f8c38877701446c342e584b21fc212bc25904dd085e09e875c836f15641dd4053870e151c8de8052802300441728749036e085c45f8ca4842f095c3a483d3065e1a9c10b87dd0c560d2c1a982b5078210ac7a1829484af095c3bf87a9209a3114628863f20b1095e0f68749117e2d1a0dbcc25036e07945d141b780220b942368703057a12648618535018a494c3d4904d0876437c0d6836318a20a9c12b89350ed604e463f81b718f112660f68b0e88db10ec64341fb8f8a06f48e6850503f50b9600886e103ca07b48c787490f360e04587853505ca35346a08ca50e0603141fc87a91a7e10443fb85791a8d0b960f687490f362c3c29a81e5231e1b841728ce319ae1c0c82d87a919a210443fb857919b90b960f68b0f0dc20794643803917450b3617283b2802330e4008829f19c611b416643818e920e02236c05119a10f4e0f28bd281071d243cd4011987217ec14f8cb103da))) (q (q (ReplayFast.packedGroup 6 0x18c0aa875c80c70acc03140a387aa3f4c287840f0332028c0ee475d8146069a3accd810b8235422d3c5a7159d1cce1978569030a0acc0ee815520ee0ba2396c49f1b011c2643588d1072d1bc64018ac28d8b1bc45a6429da2820d54900829d240d113e21582b10646161c227821106b63f221e5c4790df21b4427c83cb0cdd166e0d6857510d64134436839d22820d543e78ff100f6180c2ee86b909c2166c40a8461015e1f52355cb59101a2d4a31dcd75101a35c2047c377011d032e1288101083e032c05c4629970e24d45ab460f8a9a183a2b9c5f309ed14762c386ab0d3a14741ad821108563f222a1d03310d913d62a8879689973e8428e449188f2035c10890d88797380c21543bf86e214ac0df439794e2170454043898922075a1accdc71e0235b20edcf4d079d034e06d84ca813f027c06981f314f5027e069809f03e604140b981db0c7e07bc001852703220d6219dc7a9118a1dfc3d1423fa3ce1dfa0edc1f30c7e000c0f78a3d14ae022c533409f81a607cc0b9809f01a604141a881db15a6014456641db8006382c93281ef06560e642a981db0676014411f84f515a90cee2a9839703aa2b8406c8ade83b70ebc529409f81a604140f981da8133027c04c41db94c207bc41384090a86000c1958a6714ae09ec2f7875724d611e426186850d6e15cc92a866b118a1904468872514d1034e0b9810503b6034c5d08527032231ba069c0d318ca076e0698173020a0e2419d852700ae18fc1df85530322076c63a8b0918e620dc0f141db8a4e064402b863f03da076c56c8a8d24ae2b6a1dfc057173a0c1c5d3438986760e24293819118a90cb61968d888713015c8ec863f17de2fc452f81ed09de2bb408bcbe917ce06ac293847308223a6408b88d520a216e4252887686770cec1c4863f00ae0f2c27783bf18c6178c314805118c118a62a98daf1b4203647ea45e396d201445b944ef865e1ab40ac80a5090a221c37c84ef08190f2e0019202877f07b40ed92028713015c5fd863f17f20cec197838915de2fcc14f8e991762395c46a438983da298219dc05707950cb65ae808b19710a260018a491592022c544422d86ea154c90092070aea42241e7421d9faa36220edc1ed0c11048614f8bb081a705cc10e80d314f6076c144847f07320cb4116833b071236e475581210c761f221c4c051007e2e2219dc1db14f618f4196c289073207b4196873f067636e431d829f199d0cee2a980511faa2e2406c8dc0865b0cb414f8343199d0cb67ea87b720a212f416ac61307710a263998db70e6611fc0288dcd0e7e1cb431a80db05aa0cb41448e59116d0866052840d0df60fec0d341db9b0a076c028863d1b31076e2018b610e66365c2a98d8d0d8a03661ba821881a703640ed8df30e6608740b980d30566209c19d8f0500ae482c1df83890bc61c1c2348713053e33343848b1e8bc70a7c66a43898aa601447ea87b7209a0a7c3d5905110d62ca41c48cda877f1d74028829f19c908fe56c805115c1034e06c81db0e6608740b982b3104e015c78291b905c203c41be86090c6a441406d80d3077e11fc11f40d981b207b48fe45bd8b7a36ca06cc0d90c1116f60288dc683b705cc10e85bd1be61ccc159832f104e015c16c81db06770df43048635220a036c069832d077e11fc1278189108e0cea0edc87d0732154c0ed8d8b16ba362465c81950e4e1adc37c868524aa0b1c0528ac483b7154c0288fd51b3e330c5b387b7209a0dcc0ed45bd82b615141bf82b3065e05440e480cf0b79120e2958525170601445ba42e1853e46e407d83990606335216ccd8300a2364a16ac34d06824414304421d820a2e84413810502e6178c399821d0906015c159832f05aa17bc14f869315ca2eec0ca8bb485ab0df431a910501b60cb416a83bf049e211c745421d83da18a206cc0d906fe087431a9105065a09c412782d905c2211c37c4693853e142474c8bb28c53120c2f1cbe90e662fbc2228be714be07b457681951d322fc402bc73f00ad16ce294852b15f1120e00191e0881314ac2928af2880707b453d43ed8b661fc21c4c8850e250c165ae805116cd0b1e46288cd209a1ddc0e984fb1e3905ce0938c2a82bf019c10b4127865e0414093837702be0c143ab81f31d4e016424180030c1207bc1a5834d0712304c432888b07da05cc163885f15cd0b1e16387dc82e72f3467b8b3d126a05b40b943ed9796347c67a923b1a2a1b0c201408f8506023a189c2b10d410c160f983051c162a82182c30506260fb42a9832f081213d61ce81950dee1c9a204c1f3154d0fb60f781f314850c4e0f98a58860b07cc1828aa482bf0d44093c32f020a229c093837d0626057c27a85e307da1ebc0f687590c521a4c15886a11a2e2cd46888409058e23543db86cb09b6410a349c37d065e33dc5968cef058e1ab446a8eb50df118a62a983a90fe633dc6778693050e125c3148cea8eb3041445381270626057c27a85e30f5e0cbc3f9855306fa0b1c46a87b70ffa410c3ac88228fe707b457f47af87da0df43d78a9905621a8455047af8c123c0455343ed8a521c041f681ed0f5e1fcc20484fd185a0ea461b47f38aa606b459e8b2d07522cdc27e848b2372450440a846116651ebe1f681ed15fe154c1be832f032a166441182c70f6e410c3acc2f90e4e30f21f6c32f0c12) (ReplayFast.packedGroup 6 0x3b2c0df4131951e13f4197813714f503be1c783750e02154c0d685752372481c43687ab20a201ec0df81c1079e1c4c38a81cd0282029c2db84a9000a16e444a84170822187a05eca8f151213f413d8a7a8173154c0318f05164e2a4c66c81f3198242ec05c8ce5017a13f466f82b3009202942428cb3081a06041fb857719a60aec2398cc8817b0e3c2a98575023221ac0c08315210232ca05cc063152607cc660838f19b23c1419780b909fa04dc66f40b98aa615d4903886b02c641340748cb3126a0b7c66f4063809a02e457180b900c63c1402680bd026203bc2f7875a826302f405c80631e0a0134197880d0c1e15d443687ab20a248dc08481390d0a0b9c09640bd817201345d240b980c63c1415e81ad0aa615d4435886d209a414405c8b110e020dcc92a871510c21a1405e81f3065e09841c784f12086096c3f8867902620bc415787ca84c3184c5ad847f04ae2d9c1ce83550d6e1be212bc65b0e7e19c205ec0631e0a154c2ba886d20a202e458883730e2a4954380886b209a06b415e8a4f00ea1a1c1308a488173018c78285530aea21b482887ab06e202f405c41d18aa615d4436886b035a481c900807b0fe2019c3b8412d875a1cfc8db87a6817b10b438a40b99e0a018c2a9857510da1eac91b813924a602f4060837110d641340d682bd01720cbc0e8838f237213ac82180f100ce04b412b830906361fac2ae8a390e0601ea184c1811911095e39f821f037a0d4c1a282531eee06ea0e8c32f03e6154c2ba886d0f56494c1b8886b1b2207446cf908104ae35620e8c80d03e6154c2ba886b109241340d68d891b2e122c49a8d5901d2058c273920703a20cf422f881485bf0cbc09b4261871e46e4278904308b2096c03383ec80c70134031826115f22bcc51e832f09fa2bd41598137014a2bec2a886ed07ee2bc415d82fb15dd0986031804d05be299c60584fd18220acc0528485081a103c1fb8c0305762fe47f1847304c210e216fc063009a022c16f8a6517ea07cc5f482e90bf230341c8817111a21ca439386410d6e0cbc606847f014a1be4206866f0a3a1a741088bdd07ea1b0c60342e988fe1c7a16fc08b09fa29540cccba1014a121420682b307ee0aec5cd40639e0a154c031819900ea0b7c5c78a5117022d9427e8365170e0acc02480a5090a2d5c206818107ee15dc15d8b7b08e62dc216fc06305be293c03a8b5f03322e0c19780a5090a0c24195840d1e022d4415885871e6e426216fc19900c6154c78284fd05be0ba4195cb0d06131214052840d056601241fb82bb16262c1c3bc8b0285d3154c27e82df06e61c0419781ad14a629ec0248a471f62390c92a8685094a1be452686b710261b2c22a90ac85bf01d45248b610566029437683f705762d7417d8b5a8333018c2a983ad065e1cfc40691b70cc206f471f8de90da606ec1ad8ead16da0b7417d886b209a18a2031c04d0332018c1958add1b8e01d46c8832f06120b7c1ac803905d2369a195c04d0332018c27e80b90613322416f8c8085d3161c28e83ca85bf029437682b300920fdc15d818b0f5205263bf8c6880c701d41978f0500c6052416f8553071e05c4468832f03b61adc3658c7c85bf01d415e832f06e2154c6c989ed073a0b5e0e5823d8d6e076e05286f9058e46220e5d12b1026076c3654149958e2b7c0b8835d02922af2031c08b057a0cbc1b88553035a13f40ca80d90b3208f4031838f02e2410c1d981d500ce072c05282c680c701d419780a50dda018c6cc8d7b1fe21dbc0658163010e226c0d34063814a1bb403a82b300920fdc15d8d811fe21dbc0b180628577032c1ec802e847b01d485b41998e160eb432d823d065e1cfc4068de9037a38fc28a86d306b61bf40cc825115ba13f453d4251890a086211ec3ad1e0a022c11e832f0e7e20348db8de9037a38fc36981bb06b63ab46d18d5d061205c211ec08b057a08f41d684fd04021cfc4068de9092235ea100c5530b3203643808371035a0e3c0b890430766075403381cb01e2233410f877704821fc410082f1042d08f61bb832b1db5072e380837110ee1f1c343825b07d905be2db859a82ab24d453d4149856216ea024c6dd009104de6f986d5026e379a05cc075017104de6fd85188257118c0108b20821321dc92a8ae48173013485b407982da16c2037c06f189624d45cc406f94aa26dc49a83651839018e4038573047901360f2844103be018c15882bd0642060c88c8235076a1adc177819303ce072c05c819f1fce0d145078e0b14f613d4782807905d21f2402682bb13961bf42d684710cce15dc21e847910d621b4095813711a22124828848900de13f456391f715bd01be8d684e900de05bc3d288910fde04243588ad282131c9491985df063217dc80e40798326018c15880b91c163c1419081832232283c8ce84f514f63f9c1b0819f046a0ed40d986850dd601e408484fd0a3a0934238857710da41443898adc8213407c818900f206e3ef42ec80408173018c1da82b10642060c79b83ab036617840d3814902aa226c0ee810904a21444289800101720664075844f09f217420ccc2df05ad018e70580630e6629ec3cb81931c161c22031c6ad00c629ec0cc879789fa29e23aecd6d0b82371a384cf0500c629ec27a87090ae90666031819309ea1ab478285750e1229ea031c32f030a)) (q (ReplayFast.packedGroup 6 0x208426740a1809a028406081ed057a012404f84fd0c7a2a3a060c0a1009a0af402481270732027c903816301d207b40e640a1809a07b415e8049013e028427e804d151e0fc454a8f01150d028615e804d0092049c04f854d0aea21ac0f688371529023e0f7804d83260134782921302b21ab4463404d857a0124093809f0142013404780c109fa03dc31e829f16bd03de15e8049013e13f40c98127065e153426690bb0c7a0e6407b815b10ee1a1435940f7853e32aa060c08f009a028415e8049024e0e6404f9201240e03ec0b1816d01d20a7c6a9408f86a201360508193057a0124093809f011e0424177804d01820a7c15e8049060a049a060c2bd0092027c27e812703260e642a690bb0182022c0ad88770d0a0a7c15e8049024e03dc0288e0b1b0503de6c989111b01030615e8049024e0a7c15e80490326049c6cf80511b1101362a6857510da414414f804d16ca2d9c1f5870106e6045430d859a809b15342ba829f10da41443d5886b0732481c0b3920101ee03cc12190bb05d60134060812b1b3e1c0443b868703a104ae1cc920702ce4804079870304364972084c08f0142064c15e8049013e049c705810909fa0aca084c399240e05b414f8d5b169604bc6ac408f83260af4024809f06ee042415886a1025613f40f98a4f06ee0ac43508add011e2b7a095c39f05620ddc15e832f013e15342ba886b10da39dc0f98a5305062b82084c2bd0092027c08484fd1c1607cc56f8f01157904260508193057a01240938399013e481c0b681f3157e291c0978ac081430cbc08488ad03260af4024812707320cbc04f854d099a028427e812b2416382c0cc8cd9151e2c844de82d682570af4024809f014213f4084812b0326049c1cc832f0a9a04142b78cc113662c6c6618375039608f40fc40a1821204ac0c982bd0092049c197809f0a9a15d4170886d10d60ac46608b1b19860284141412b8562064c15e832f0092027c26683770d4204b40958021033233640478b20825b0e7c1bb82b110d621b473b8ce505062ca2084c193057a01240938399065e027c2a684cd021218f439f81ff042e13f40968cd91642482c37e815b10b5085e1cc821683ff0ec40f980bd039b0e640ff4109857a012404f84cd024e0b7c0848e0b073213340e682e7060632d216fc2bd0092049c1cc809f099a382c0f982f085771d2421942b3853e037e06f8d54839b13340e68198828b07b4549829f1591013685d804d246e494c4fa8144855f0af40248105240909ce14f8ac684371ae40e84217a40e05b490080fb195907ee1cc9201240e03ec0b68aba8093382c024414990da1eac0a4418990d621b446887ab0efe1d646bd415b918a2334826877703a601368268701035a075444b83ce809301240f6804c819f2f8460b85c1182101360268a55009207b406741318e7e4732067c0491d761bbc024832f02a20dfc067873f0cb606f48e686d30a0a0724402880a819f04c402482731d760cbc0678a7b02a20dfc0c481fb02b63ed41a58353042e154c2ba886b22362b02098c04903de09cc19780cf14f605441bf81310e7e473428281c910160d4c55b865b0e7e0cbc0b68091042638fc756876683f707ec10bc4fd157907ee2a9857515721f7c5604189871e3c040b6920709fa2b7a098cab701bf0e54780816d0616364a067c0490c7e033c06f91c0819f012413980df019e29c206fc273065e0acc0a8837f02b615147da81c906960d4c06f818923d23b5c0d340cf8262033c16f863f06ca154c0fd81810aee219c3bc8a7483f72b8456981d90c9d033e15981310aa601240a8837f065e18fc0f78ac9158a0bec56185450392037c06785af043504c602482af03f6085c53d827305760e3c17c813103fd0be61c781fb05e32a1c173cf0102da066490342bb809207bc544421780920544159832f04e60b7c1bf821718520b9c15d84f285cf062c43542bb8aa60b7454642af9d760122139c15106fe06c415883a50996173a10bc15b0a8a3ed40e4834b06a6033c06f87f91e76069a0ffd20702da2a1a0fdc5290a4a33620e6c4fd1e0232ba0ccccdb09fa3382096ccbb09fa32f2084ca25198501260c9804881df1c0c1c783710a56154c0d6857523724504903886b10da060403387ab00f6085c3c881cc8173196c39c81fb24c5018e2a9852b030215dc1c7816503fe09ba024c04d1e0a018c0248bbb176a2b9452b81f3175e01745de85510722065439491850bba02e427e813710da09cc0cc40b98aa22b940ca872906ea15d408a886d0c061eac82881bf03820424254868723da10a41de405d8cb61cfc26b404980c63c142a9812d009229045908b2903e62c6c905832f00ba15dc010847116460acc052840d07ee2c7c15d82dd16390176435818121022c62024c12d0172154c0318f05057a0dd4157838f009201744de8cdb05ce072a02ec049057a09e47828063017204b415780ef071e154c0ca80d90b3213f409b81d5242a21b407883150aee11c41308ce119aa0acc052840d05ba04a41fb805d1995012615e82791e0a018c05c812d055e03bc2a98a8f152a065406c859909fa1b2c821921514f60be40248a86855f154c15781f3198632ec1ce81950d960b9e35b832f03b50abe03a8a8884c308f4365412d875a0cbc39f81bd1bd238fc369835b025904de1ba87ab20a2) (ReplayFast.packedGroup 6 0x129c25181750f420bb42ae8783041a02543b18263817607aa12dc8d12386096c59e8b370e160adc39f86d50ace0294300829b0de6477c071834f0975096e589865b01722c4434787c11c6e1aaa115c22706ca21ac43a8289100208a64db80d5062a0612113c0491601086e03384751066002e3c9879f0015001e00382170146086c5da8bf5044e1dfa10dc21b0146416c113c7ab10da2e6c1ab8b9c8437028c0248bab179e022c5ea80a5036b12143a4871908da0ee2058c35715e1001e0da847f0146077400380b104362ed438f829f178d086e82d910909fa1eac3fe80d50436089c14f82b71775089e5e48747177d086e09880b90ace3042058c40915e613f415b873f15ea2be4373868f0f822baa003c1b503ba028c20482170436001c5cf4073814a011e21f9252800f0e4438181ab014617bc1b1905b0286442427e87a90f5a1eac3d981a911a2225c4368315062e48cc39485770d6e001c34983351795001e3208279052e08a400383e91805001e2ee870308b6115c229881f091e123425284a30d9222cc45a88bd1176217437287db0f0e461c44782a3012a001c85e820f00e6170c131825b0162011c2c541b5814610240ee822b036a089c2ba854f17fa442415b8c0283bb028c0ee42bb856232ec159d05b19390ac63bf83bf1af2050c69442af855e0ac414f8fd5163d0ac61ff8b310bf61062157c0b9236e1b1205cc21f068a02e2152cb2f1faa2d72144c86d10ea414440080d5053e09fc4088b51236e2cd213fc2b70e7e2cec8da8b56836b11fc204804915e2153c2ba886d20a206d431882738e7219d2115c0a30812085c10d8465044f21b43d5905b173d086e6069109182e0fa4284421781462b8a0eec04917290616589804d04fe2c0a0c1c43f244500be19491a3074a1a7c01740a383ce07948fe8441014504be25a8d7681ef14f4290841f0989028e0f380f7025e028c0f28a7b03be07749098049008615a40c291490d6e060c10b886704260e4491988d511a2414438a822708e62a2c5568a4b035640348708704842f03dc09780a303ca29ec0ef81dd0ad206148a486b70306484c8fb82891585077609780a303ca0f0c53d418383ca2a540ef8a5301ee0764115818281ef04bc0f280a314f6061407b40e58422039207bc1b30a7a125c2b483df0c46107443840a383be028c07b81dd03ca2a2c2398a8c83bb085c0ee80f703ca028c097821b01161dfc3d488d10b8211cc43380831575086e0f28a74842f03dc0f280a303b107760f280a3054a03da095c473149903de0f381dd01ee079454a854d03ca04bc0248a8506da14ac54491f70aee1adc436887507a204aa0eec0f703ca29020c1c52b08622b4a07bc1e70a9a03dc29581ab0146079402481830aee21b443a87ab10021bc43bf83bf24a608f456941838a562ab455580c523ca0fe2051c1e5244a028c5208a95030611c40f2812f24ce00fc549418383ca04bc0c181e71511060e0248a8506da15342bb886d10ea499c095c8011526403403440a383ca04bc0f3821b03ba085c0958273025e060c0a58471007e079c097926703ca2b24238829f01462a92139c47124ce00fc0cfcac901d22afa095c1dd042e086c0f381e5025e29240748a470306052c09584710147046c0cf80a2842f07940978049148a0394318821683bb086c0f381e5244a153409780490aee21ac436887511a21eac40085c114de03dc0d583bf24a608f455b8183029641443d5853d24ce2b24249850f0e622b141f08e9903ba2a6a11ec36b0e060e4481f806884370794540421788e200fc55941ff8aee11c401f41d18cc62b4a0e6ccb722b633e20d1c7fd01a90666052811a828b0c5c382412f83be07940978199034604bc0a241cb853e2a82097c1cb103204ba0e5c1e5009229ec010886d0f56072c0f3867e8397079453d802110da1eac0d1810520b604aa0d1c441025d06660f38ac683270a7c68b414583ca068c550412f825e079453c412f83ca149407b812f028a15440c9905b22121eac436857708e2079c1098ac90e9218c433a419383ce0124555414583ce2b2a097c0f70a4a0794540812f20b6050c88487a90352234418a92330d6e0cd453f412f809229ba096c3910e060d9c0d5886b10da21d446887ab100248cc0e0822505e60b92095ca41053e290a07bc1e5147d02866498cef01423422074c5c10f620352060ccdb1ade36a4050c38b062e1df2047c79d1661013614f8afc8093023c2948523009a0af40248105057616cc0f68a66811f013415e8049013e041409380a1011e030427e80f70c7a03a2060c1930182023c15e8049024e0284026809f0a9a04142ba886d0f56414414f8bef06e61c540f6842d15d9042643687ab053e214a074c0c1011e028402682bd0092027c0828127032603a470584fd01ef0a7c5f440e9857a0a7c5f78bf1025e07b457640c1811e0134157408f83e60ddc0478e0b057a012404f80c109fa01340828a6481830af4024804d065e04140938a690dee4972050c04d057a012408280a103e646fc5d740a1809a0af4024810514ad023e1d1873a809b0af4024812703260134047852903de0512047c0a1011e0af40268049013e049c0608e0b03da13f413940c18142023c15e804d02a20dfc0c98049024e0e6404f854d240e15d40b6886d20a20a7c0f68ac9156e)))) (q (q (q (ReplayFast.packedGroup 6 0x30400380e710f6012427e80ef01fa02843d487ab10da003c826812d98aa02e67ea835719f1003e2a9886d0aee09e402480ff06da4424007865b0e7e02e48c88d96801f012407f88d1209a154c0968cb9001e362a096c3571132360207fcd2906ae34aa07ec553009211fc07e812d06da416c88487a90f5621b42bb904d01fe087468140ff91a24134211815f07323f540e981d5197211d40338243056e20cc6c5879f01fd057e31882b70e923414790866a825b154c0b98d2b1faa014406c8d35056e34ca07ec55301fa416c88487a90f564134468886d0aee0fa46c48d97101a22646cf40fd88fe154c69780a507d2203430081291a6634d422181951e4219ba077c007160903060038c57000e039c2a9887b0aea21b43d5804901de02845ad80c1000e03bc02480e70aa621ec2ba886d0f5602845ad905107d621ac468904d0172127c1ce87cf1fe2470c1aa80670bba1c0c49c886d104a21ac2a981ad16ba104423980f50c86207c247848d079210dc0528485087d03be00380e70aa621ec2ba886d0f560124077905b193a494c05d847f03d503be2a9887b0aea21b4828886b209a012459f881116ca0fa415240e781462e62060cb2f03222d72050c2b10565025682688d100731d3c7f8400f873a1f3c1148ff0800f001c04a80390142003c031cc2300170d9c295838f0aa6416c3d487ab08d24134468806310da410c0ea87290aee0084151806708b6002c3eb400f8182003c66d8c930a56039c66381911999039e15b8ccd19b201163678fd4801f03041b3852b0aa6416c0a191090f521eb43d587b3209a1f8c42287fd10da26dc06a857700420c540078c2902be3f5466985fb1959003e82690430aa60e3c0ea8067035a108c0968fd5050a0a0413e8475106620e4876879f116222441f781750d8e17fc007848f055217a43f880fd0d2212e402282d0818314ac2a980c119b602e466c87350aee11c438f40c1a0b644243d587fd10da035401080ef01cd02860248ca301420d9c1c780a50eca0c540da80491952154c653819504c1028629580490142327c02e817303223282050c553009211fc650871f02e63f5406c82b7194d00e604a803902ca06fc10080a1053e0d9c295838f0aa6318c3bf87a90f564134468886d20860754393821b0aed02860608193053e3424050808b0bf63452060c1ad071e03042a98c7d236e089c6ae82fb1ac9089e05c91b71ad903061778317028a03043be80b91b4d080614f820102ca06fc61a827906ce14ac1c7855307d231ec87b81710e6a1c9c82685772086075410dc4db045108060b28201053e345c1c781ad056e1cfc68a81450b5633ba100c47f0e3e31f20a2c367054e05120dfc3670a560e3c2a981ad009213ac9038575062a058c435886d0f5606fc0e08139057e0b1412c81a70fe23e6c75c416586ce14ac1c7855320b644243d487ab209a1ff4436829f208607544db80d50aee008418a8229025a039c434815f82be346c3a38cf482bf17ec675835719d9039e0738c6b06ae31d2096c0ef025a0adc39f814d1a3504b668e8d1f0e920532077c09301cf02e48db863a81270fa46444039812a14ac1c785530092086c07389d9012634dc1fc808b053e1ea43d58d4302e621b405c85771a8a059401c8d2281cf012407784fd040204b414f852b0aa615dc0b9815f018a00e41ab80e71a41057e23883670a56057a100c0ad00920804624421b812a012410d82271a8a02b41f48d4306ba05c42038d22844f11fc1b3852b071e154c024829f02e602e46a1815b0e2a184c12b421b853e012407784fd08fe108c1b3852b0aa605cc100821b025a15dc0afc15f0f52098c0e0415f86ce0e3c2a9904d11a2018c0ea872908b60832096c70306ce14ac1c78553035a21ac436812d209a225c3d5904302be0752100c52b040202e432d8de71a91086e0248c4881df0d9c29585530aea0a7c077886d02e61eac828842d0e2a312405c8c46812b2bf404a822704362dac0c2835716e906160c2886a80f30c5c03c4185a09a061210dc29f0436413443580950481086e04a821b048b21ac120cb0704570d5c584421b95fe410c2a9838f03aa089c1b28095243606b40c285750aee0084114821b043e02e4120822b06ae091415387f10e022dea122c80d08d508ae4068b6c8453234403381ad0e061ca4393845b0bba08a43f880ff04de0aac43c4229848a091c059421b96e60d5c5be420f86ca08a20c2c365009221b443a9051100226dc06a8315055e0612056c29f02e5025657e80950a4a3c1414f83e9166902565858553045615dc1138423071e025401084751066227445880ad0ff6231414f80d5102209fc589820d0f7a236439487270bba164a106c38f0aa6410c10d81d4815b02542a9822b0aee0084113838f0092413482181d5053e02b207fc1ad0e0609bc3f882a902e902b60338163084611d4419889d0f260d9410d80ff04b602b4137858c812b089c1b2847f071e154c0d680950f6e41343de90510ff621ac46c8811053e03542ba8577004209fc58987030e521c9c03d86410c8e114c3fa848d094a128c36488b310ba1b94447820f0bfe2104309866e812b089c1b2847f071e154c0d68049208607547ea816300ce03d411585750aee008422d845504b61fec46280d5102209fc58987030e52235403d87f5091e) (ReplayFast.packedGroup 6 0x6c2a9838f23ba07543db904d0f561fec82290ef02720c540268063008e02a43a18471018e1d2410c40478f56011c3bf829f1a1605cc82d80d51a12020c67540638aa603c41c781d5209a1fec3de87b70a564774024809301521d0c03180c7999211cc6694063887630a4031888d102502a664f84731941024e1c7836721de14ac3d59223208a06ac02480470efe096461f905b01aa0afc19f870300bb01746d78da70b6a358202ec43b0e9236a43cd8d62809b154c078838f03aa1edc3d5852b209a1fec3de91dd08e2013402e80930e86416c61392671845024e0248c1a80bb14ac3d5922301760e3c1b390ef208a06ac0248047053e0964216825f02e6416c06a82bf067e1c0c04988690c6234542da8cf4809b108c2a980f1071e07543db87ab208a04e429591b9209a1fec8779223007602ec1b387bd035609e402680ef0e860afc15187d90f1a031c054805c81df14ac0248169194604dc1f48ca6809b0e3c1b3855301e2075482687fb21de1edc3d590450a56488c3de81ab008e096402682bf00bb0cfc381805c812711243e18ebe80bb0ba4049404d80920fa4623401b801a013402e81010146057c5d880ef00362eec884820f1769006e2fd801b175a18e45da40ef814603ba080c0a3001a013402e8121053e07aa02ec0fd00ba028c080852b0bde08040c941018092061c84481be809b0594026800c81fb028c5c8404d809a0772035c17d02950136051847f07d22e94884803f173d011e29583a6801b0034003821701e2154c1c781d5209a0912006c0a3216e001c0788049042e154c1c781d50f6e413482887fb001a0ba40c1804d01aa0ffc13f85b510222cd2006c00d008e2ca458a8051163d011e14f8afe801b03c4080810315fa154c1c781d5209a1fec0248b0101aa0d944db831508fe1edc82883e91626204c35b804702ae2c0c1d2869f001a00ba023cb1110222c2a01ccb5710222d42019c8d50f6e21b401c8574800f028c2b7800703f1007e1af85fd23ca476a003c145003e00cc003804701fa01ac084c52b0092006c2da818901821c04084808b03223232084c1ad1a5233e46a883991faa0a9c0e687b6818335fc0c88d0280e70a9c7b9893480d7001c035801f8066028c07e801f00e5023e30e88c5012a0452039c1b500e6023c08480c119f635dc23484b4818301440608cf882132cbc5ad83b716b901ce5d78bc117ca2f9c0848356803f051401980fd036a0e7438181850a5606b405191d9000e15bc00f818900e626cc65b8cc106ae11cc20881e310da04d491a887f103e41343d5905101f217747f88133093906261968d7680e70e7429580730aee04d443f886b10da062423087ab20a2157c3bf8505102e35fa039c52b08e2012c3d48072831321ac2038188803f0294242801e836b1cb46c086811b1506160a280fd014600cc8ec800716362d6c5b38b5d073a1c0c29381ad06ae11cc20882fb10d648d440f8b65209a3fc427083c316c1051607e80a300662bb4058cbaf17ca1dfc3d5886d06ae2f9a047cc8d00a232e2025d04d11a22262023cb050067001c07e8033009602c40478047028a061414f852b03220d9c1c785b5195a029418b8764828b05cc0a281b506ae32420dac8750e6a200464c80d5040a322a0a2c08b0efe1eac43683570036343a023c1450a5606d46628fd50f6e02942428046836b0a7c0a2c38f035a05cc647801b0b6a342c0a28cea811f02c4025803301fa001c2c885270aa6023c0c887c4811f149c024808f162a15dc32788751676200410283fe8163012c01980fd000e028c05881b5041f028c02481eb053e2eac5d9835710ea200406a85b5175907ae5d480c1178906d605180fd00660482058cae515de2b9c08480b082934774142922a809700cc05180fd000e15bc0528485003e484c0b28031009606140a48c33053e30820a4c19106ae1cd40a48c988097484c0258195832211cc59e8fb116750616295804902e606441c0404b8f8a2cca00fc53f07a21d2493083c3081a02dc025862b0c4215b484c8347003e1602090c121178503be5d48bbd060e2eca076c5e3166102d629381908067001c019806b843e094c01ec65b02621cfc28785050ece47e43364033800e03f402481b5008606d49098485014a04a492480bb0146103438c803300d60f6c076803d213202d40f5838f01de1d9491183150f5241348218163110e12fc26086f9108e1c3c27640ef8aa60654018822b10d606140778407165107ae90985ef03d6488c3d5886d0aee08065ce8473173507ae5728aef15e20bec57c41b5890a02940949249036906fe5e7835717a106d624280a5081a1d241e18fb309ad06560248b1716822d0c17d8b48832715dc436887510021eac911904503561dfc11e8bfa830f2eac3bf8bce830701240568b1682cb028c8df415f809202b45d540fd8332001a077c86b10ea200406a820f1631037e1948187034d0306340877e81430d9c2d884db0cbd011e3d58182801f14ac2938aee800f0124003887b01ce003c5af8cbb008e35e415887ab10da0d5c6c140479976012423f80a119fa02946c18fd50f6e1eac02340a188fe34b42a980a11b1a360c052812901761cf43d487ab209a23444368577113220346c940a1819611fc26683e90e3e029438c83d901be0f5c01783290db61b4435a83ca801f)) (q (ReplayFast.packedGroup 6 0x34293802f00c6001c05680b10ffa1ffc828882910c2213a058c0b1001a00bc14f80d501662a044068747153102ce01e8365136e003402e8049000e00bc056831514fe051c8a1886121022312058c03d001a01740248007005e02b42a98ab305f62aba056c3650aa60f1421a86d9062a16c40b183f509ed02a63ff882906ae298a047c04914b5010e2a8804280bb00340318a74805f001c20180a900ba0e3c2a98007005e023c04b8365009202b40f685b50126187414f876902e60c5c54c40ad815201741c78553000e00bc047809702a60d9402483ad001a1cfc8db81310cb606f4288858f0d9a1b4c834835b03761844309809305f61da455783171575024e0588ab280bb001c201800700c6024c054838f000e00bc047809702a61284391806300920eb4006873f236e04c432d81bd0a22163c35b86cd0da641a41ad81bb0c22184c02e876915720c5c556405d9a760c0402e40a9800e100c0518007005e023c2a680a9012e018c0068a670bfa193a054c063014600345304097870e1362049c1ed243d023e047802f000e025c20180070166024c05480f681270124056855304f202a439f91b7037a1adc1808d6d05f6024a054c0a903da29fa056c0ad0a4e154c0778d4305f634f2077c38f09fa02a4903816d236e349a059c0070092014c39b80b3087603bc07bc1ed039503be2a383870e3a1a14293838f0aa60d9424584fd004204644368843096e0b1480740b3853e10ec0b94097811e00bc003840300c6012404b80b301de03dc14f8d0881ef1cfc8db81bd0ebe3572077c0a918d102ce69d84591a6d025e031800703da10ec90f408f805e001c20180a3000e012404781ed14b629940418a66811f028c006843b23c100be0068a7b012e00bc1b280b3150203bc0478a7e81df018c01840b3879a001a04bc00d14f6028c609836500c6012401780b301de03dc047809681ef2b7c0548ae081df2b440548ace816700bc0318277000e02cc5408f0100ce2af41948749078a1b6c37d40b3871e09dc5698acf1e020a7c1e284fd15722a7411a829c811f023c43040678e060e3c0d68021091613f4435881f060646e48a08197240e1044209841500ce177405940c797f211cc6014063801a018c5448049000e031c077856705c6018c00680a314be03dc462813108ed03be00380ef00c6003434b80ff94f6008456340ef818e018c0068007009221b482882e301de03de5558ac904ea0dac2948e330e2503be0068a7b10d6413402480a300c6031c4369051000e0b8c52f8275126a16d455b40c78146018c00680070092031a073c6070c9a1e2445040c7a3b2297c56582a1159214a406388c5119a20a42bb804b1589031e34b827480c7018c34b800680c7018c00680070146012452b8a85151e14940638a9501ce008453d82a10e8e2a4c3da8a8681cf0124542886d20a220441508a92818f2a3c292855300922a142f38423018e00842bb82a1152620444628e430e0e4134025820c818f0e3c2a980490bce21ac43a8181209a23444008a8703aa1bfc4db8315050a420454140939a1a46dc6b24063800e06c4049870b018e159c36a80630c1a125c087817f01ed018e04980c7001a018c53f85290e8e2034056829f14f21ed454c40c7807a001c006806314fe29ec054869714f102c603c8abe8153020c22c40978dde0e3c5598add033e008427e832910d60c0c132409380c600f40068007012629ec04b80a902a63f5a054ca7f14f201247d88a6f14ee204402588c4812f00345404093807a0034003842315021a5c53c8703071e154c0d68525004213f4245886b23720b849039141103e019c23080af0c0e025c20d408382f60082031c2a1000d010e1c88118807b0034017c0a314a9006e1eb8401005d00360f68007800e028c006801b008602c4031873f021216d41d6865b037a00f43698253183d001e051800d0036010c05880630942111429581ab000e03c402481b50e060e743e78813026a48043db904d0f7a1efc3d5886b11b204bc07f91c324be114c09d850309a219ec3f0885109fd018e021800d0146111400d852b000e03c402480e705761ea43d587b3209a21b446787cf03aa15dc0da8399008e10ec0c484731061011e05c8cfa8087028c2b781f90332024c00680a3088a006c0d5800701e2012402380430152018c0418cbb1b22360c67e870107323f54121904d0f7a438419f40a98092003400d800701e2010c06382e90151031e29581ab00921c0c1ce87cf24021edc82687ab20a20bac063905b197636448708f6f0e29031e69681371a6502a66cf8d93221234d2023c0f100920fa415b804d03aa1edc3d58859008e014443182d8812700340734083a0b644243d48d03209a38b2031c5531a5a34cc0b980d91c5901361ce83991a09011e0b9905b19f9006e00d80a3216d006e051800d15da154c58d800701e2006c5ad8047009a2d742938473032204d459783950dc22d2a026cb6505f60622023c00d16ce028c0068aed073a006c5ad8527000e03c45ae84730269006e0068b5d00922c6c0238b67056e2d9443e847f167e0dac0518aed05d22cbc7ea87b720a2006a023c0a3001a2bb400380f10f9e1ef446c8049167e2c6c1b58b5d1d322cbc3e787b720a211fc1f4887d16ca006e408810c801b028c2b781f9001a14ac00380f10092) (ReplayFast.packedGroup 6 0x29438c86ed090a0ee426b851f0b3e401c8168b99174a2e5c18a85d6821b1cfc19486d70dea01de052871900ee0942037c007021e0df40379105049e0294376928d1c3d01be047854d000e0794753832f00de003c08681590d5a0294376888707f61be2086c10d17ca2fbc08b8bf0821f001c133810f03ca2e62087c1e5172604365d38b9b060e2e72084c2bf01dd040e24283a504960294035810302520a4c11980c882070294035872107ba103a080c09503c503f61b6886d136221d207bc267188202d461f405d8a56017427d920681db2314466904d0eee0754223873c818303046c440e59a0a360405a8d8a81a70d9c1cc85531faa03ec3db900d239100be2a8852b005d018e60b8e5d17ad012e2d08d80801f07b400381e503e6003c0258aed16ba1cfc4378b2f016a0d0c5ad404b801e001c4378007001e12140258063071e1cfc60c83b90cae184c2569007062a496a031c007001e121402581e515ce2be41c6873f18320ee432b8613095a1db43b4404b8c6609ca007c1f303ca001c0078b5d16ce2bb402880e5073a2cbc43e80a5090a1c641e3802d00522d6a016c47306ae018c09a400f83ca001c025800f01da092c080802d01a63c12076c52701da034c241888a80c721b40788825066e04a2025cb13000e03f4014804b01fa018c35380e5160e029438c8485081a001c07b810308e60d5c7d8886b170e398c0c5410384962d0c5bb837d114a13bc799404b800e0af4133836301fa018c00380e51612040c5b88fb100962314408803118c5040e23983571f6221ac0c08e6316ad03de2668f0101ee467404a8ecf10d60e941ab8b4e81fb018c07e817300a22c2207ec063000e0af407e836300c606b41c88703090a1a9c072819516662dec38391651d7a184c337864123863a5446a88d905821ef43bd827d03a9018e24281e5000e2bc40728af900c63ec42398aef0c6a036c0698af309fa099c42b808e8203189c90940fd84ce03b207bcf010e060e3c0d681972402481c2ba914109c221ac40a8e6308c22d3a007c00f01a61022077c39b0e061b8a014c635005202c406d885681cb15e400340bd874a0bd2059c539081502c61338220809b0e3c02640ad8aa606da051c749046d027e0b98ce6803f095400f408f857a027a037c2bd024d018e1c8833280ab0e34181402b87260bfa006c55b0965001e00f8007014607bc006806300562a4c52b855300aa01bc466877710520b7433b406f811e21da015c01f0056018c545400d800e45cc006403d88e215dc43687ab20a200f2015c02b00c60154006801f0bca2a4a02ac00703de007c0318a4080574994003401f801a007c2a9800703de0cc4015852b03e649ac26186850d6e01540459255118a233482688d10eee20a436592530aee11c401f81d10b6a09ec0aa8ab880ab0034003926b0d361aa40f9801f005614ac8b981ef00aa16d413d84b114f6039455f886710790156003833109861adc0f9801f005614ac006917303de2b841ce86cb246a235446884710f560cec1df9253038a2b4201ec731092500ae0318007066200348b9801f03de4894528926b09861a1435b9255118a413446886cb14a616d413d8155148d007e051806314a90036006801f00c62a3a00fc00d000e018c00f81ef007a29048848a92803f001c0f7800d00c600f4006801f00c6001c3a8805509fa00ac54a8a7b064e001c1988a41150e416c37e82a70f521a147f68ffe8057003400f8063000e0ec401540558aa614942ba886d0f56416c520402b948202f41b6806e803f03f4006c00703de003403180070146012400f8f0514ca2b74015827b0ca2015492a808f8d0a49aa02ac553118a233482688d110521f3c8e1857708b62b52015c75715ba293c0458acf15620dac78283310056194426184790da6380c070402b866249ac26186850d6e015200fc0070e9a0dec0068063014601245328ab1149e06b41b592650d2a169c0758acf15421ea40628243073239443f882a721e62af2006c00703de001c935801f0eae012419880e10b9a1a1429280630762028c01583730e26232c42280ad14f609ec04780eb0a4a0dcc93586850e2623343bb88c511a20cc426186b70eae003405886cb055902c651e81c314c100360068a5a815b149427e848b203e40dc807831d096d00ae003801f00920cc426186b700c6028c015408f8eae0532015ca6714a22acc1b8806f20b613f43d48a7b11a209ec3658ae0803f001c0f7801f00c600ac27e8a7b000e0dec051869505a500ae047836b000e0dec292806f0662130c34a86b7148649740158a52803f018c051800724ca149400f408f800e4994075875101460124047800d801a2ab452284fd018a1dfc53d87a9066209ec1938f8b156a3fb4554406f8a4a050c02e400d948a296c0068aac80c707cc003405d8aa6150c2ba405582261c4a017d11b106900362a98527047d001e0178007001a2a22003c02f00c6028c02e800d000e084c327855314bd001e0068007005e2b22029c0a50e3101062a6855317d5001e0318007001a010453d85bf00aa1d241e286d903390106006805d005e001c1e68ac7000e3adc34283c50ba61d2402480530a4e028c01084fd091621ac4368875209a210c40084b7201e40dc020901f065201ba017c02f001a29aa01ec049150900be02e803d0aa6))) (q (q (ReplayFast.packedGroup 6 0x14a40048173004e012403980050c1218f40fd84fd159e02d456a4097804e024e19088ac810300240b98081071a009c0248073000a18240498ea70c7a48445338abf0c2e2b72049c073004e00141048a6715a202d456c4081804e012403980050ade3c64013804900e6001430480810c7a03dc435904d23fe297a040c027009201cc00286090a9a08240408213014d009e0058a6f0013024c0138073000e0014001873f07e611040048097014628fc00386090a52153415e80d1028e03f42e485770d0a11c437e81a50819028e03980070146001453f409780e6001453940938016036c013c00b03be001c04b80930446009c53085b514ba02a406a40978126088c01385b50c1215341b1807910de2ae454c80b51575024e0608007004e1cfc53d854d014616ac049808314ca020c2a6836300f22af2049c363057a01060498a66804f002c0ef80c1004e025c003822310de01cc0208213000e0204053c57710d641340534027804e03fa080cac901062b1a07fc073057a03dc436905104e903de06080fe81db1eac40d40278a8e009c00340e58446001a06dc073216d03060018006817319fc56340a7829e297a040d1fb243a088c43e407d8c12001a039c00706622202038c1ad0711018e08d86bd00fa027444140618652100437d405d89f21bea026c5412335012e0d6807280770db415e820b205a49cc01d40478b3a11e47014043823a08c201dd01524bd00c610886748027004c18c402b926a05b40d68363062e0a9c015400980120a3a016c485014a1bb426b840f0a3e43f47d94029890a135c28f804a803f0b3c8028934801f025484083150085002e0f98005800e002c014802d014a001c005800500c6154c007886f090a1c6437683c707ca007c6c08d8b03c611cc208882b00e2080c233401f814a1bb438c80070016003c031801f065e0ca481688070f0223543db876e805b0294003800b000a003c031852b10de189c24287191b3e35fc6c483c7073a00b2005c00b000e11ec02e401f80c60e742a9800f03b61adc89586cb02c623542ed888680170294002800f00c614ac003800b003e039401880c10e323f8c3c087b710da04b200fc00b014a00140318553001e14ac00384850e321bb40808fe301821e041ba88d50f6e21b43c291c30b4202e43e78047003e02040f1400b814a001400780630a56001c00587e7018200ec238871907b6039439f8c190097197432b81bb04d900ee007837500c6154c295857710da1eac82881cf0e2a02ec30980a5001e018c2958485077204a439f80f1009a04d2005c0a5000a018c2a9800f0a56001c391839d0fce12140608375001600ec02586cb238611cc03081e30d6e33ec3db81db0f9e0ca4040c28b04de354a01dc8d511b201843de8829017235da00fc00500c6154c00783290ec2078c629400b800e0e742a9800f0a5615dc43f813510da190407887810cde09a40944005800e002c437801f001e018c00580db0846001c0fe8081071e0d9c2a9852b035647742bb886b10da41343d590432446411401d80a7101e1e2c002807b0e0227447ea8a1c81b7045c39f80768063028c003400b800e002c01480070016092c01880a50e32043c003800b014a018c007838f0f1e0c542a9852b01b615dc01884710dda063438c8fe30ade06e4313854901da076c16385f107f64594443861302c20d2433782710e364262076cc6908e631ca06dc86b10da41343d5904304924112069c627000d002e0188063000e002c081808188e2017605280db0c6a1bb4094866f01023ecc266808f04cd002e1c7800f06ce040c2388117014a0174005808f09fa318c2398c6c8017001c080800b01ee05ca005c38f0aa6003c295801f01da042c005910901a631b2005c5bd00163222080c7490c6619d2018c0310202018c08b8279099a12841c7800f06ce007c052805d09fe404442a403182021334003808f04ce018c08084a1099a003c1c780a506ce045c02e84ff10aa1f6c3c7801f0546040c266808f000e00c41d480f708e60c5c627410180c6040c2388101000e14f406d863504ce42cc28b822e8203018c081811702260e3c00783670aa6029402e803108e631cc637810118e9045e1c7800f062a06943c740c7812a031a081c553001e14ac081857682271f9c003410390d621b443a904d0f562004188406f89a2109c79f8367035601bc07780c78f522314805904480df0afc1608e2280c7001c03781e5001e21bc313924f0052018c5f38bef17ca104423980a50e321bb424283c707ca01c4309866f0c82119c41581e280c7003c003806f03ca21bc9278627049614ac0528719090a0f1c06380631fc61e044368577020644240df810f86fa2294799410397ea11cc5fe4063801e14ac003806f03ca21bc3138485014a1c641e380c7249e018c081810f03c611cc4688c0517a248cc19786b72161043e0f28b9a82071284007800703ca21bc927852b0206071c07e90f70aea043c5f98bdb00c2068a087c1c708e625a45fd8bd90e521c9c07487c10d821aec32184ff0d1a1aba031c00f000e189c43781e50a5615dc7d8886d00c603f408181c6818f493c0638c1718062fe42bb922b10da1904412866f0c264532037c00700de1cfc08786350771043e037873f021e0cbc03bc0770df9043e003806f03ca028c39f800f021a) (ReplayFast.packedGroup 6 0x6401c8f0500aa15442ba886d0f56010482d802f003a0e44026402f800a001c12580191e0a15442ba886d074a0de4017903503ce302a00ec007003200e478280550aa215d443687ab00821cf405d905b06da00746c881150c261e048168064808300e4020800880ab00e400c80010ca100e600e8007000a092c8994037803242da00ec0190182486c0198a7b0a9a15d443687ab003a00e41c88041006e013607e8c7a808300645858083162100e600280330032486c0608a7b0a9a15d443687ab003a001c125886b11a217048288001009a0e8402083790072446c81a81e7019d013600c80b880831eac00e8019000a0c9484081e70135007600c800100b220fa00cc00b03620014003800903be07bc020803300c601bc1c8801914b6299c729850b0a52297436185fd246900660318005000e00240f7804104960e0c00180011e020074026815d00aa2aa419786ad0d42006437c834b056a1ba410a401d8012018c78080050362001c0ef81ef008201bc019854d0dde0074729850b1572019c55e401d8dde007482887030a9a2acc55883690e2a1c4c27e806702dd01be5558a5f0a163c0455b40638066001400381ef008200240ef81b100022ad45708a691ca6142c2948ac102da0764048404180c600cc0ef800900de03a403c805514ba001400381df001201bc1b1854d00660af4031807901ca484402a80410706054c125801d20a21c5438986130d0a078202ac0070706013406681530a820014125805480f3002453f808314f101be0318033000e077c00481010102297a031c03300121534002800703be092c1c1800115c229a41b7808315be15040f78153009a2b2c0668079158201561d2806b023e3cec06f403381a60012013c6330fa215c2002c0050013001c0058608800b00140f380550066009c0058063072201bc003854d001200140828a43244a1f9c03d8aa480df0e440038009000a04145218a9f153a1f9c1ab80fd1549018e005800915350156005800900022a9a019c02700120014082800b148600dc55040098066009c02a8005020a0234002810506c601541cd8551000e002c304922500de018c041807d00f648941cd8a4d0c963a6443f800911a901f65278ad50c960492031c005020a0154037800b000e18d40318609103a01f2037c00b244a001c304836307361544381808f0356021401b84650aee20ec3f38867024a43dc325872700de2b32047ca4d060e292a046c39b001601cc9128ac51492192c43f8471042600fc005800715924444039408583560d8c1cd886b10da21d43d5880124be04241d9407d94a200dc56e40738016001c3048a49006e2b1a02ac00503ce01cc002810500aa009c034838d0016001c304854d0a521c4415e80010ca2294c03dc0fd03fd01ce0028105004e00040058055006601a41c68ad314a603f41ab8ada80d300040058aca80b3000400587110ca101560138005020a002c003860900aa000400587e715c10156005800115be294c01bc0ed20b500ce0f38004804f077c002c00b0009002623887ec800b2954003860900aa00042b78005154e3c040348a98800b015401b802700e601ec0048004803b154c019400988f200fc1d74005804e015401b807300f6001491280070c120e6478084a10aa600741ba815b10ee1a140048aad011a2ae2004c3750e060e642a981ad03c6225c004401d948a0df400e4005804e015401b807300f6014491280070c12128400283af121a0022002c6091e02292c55c800500b22b0a004c3750e060e642a981ad03c6413446880951fe21f3c394872708c60454116816b01e6192432286b910da1864004859480f7001c3048f010ade01a455f407380022b8452980730bca2b4a039c001000e182452985530ade078c8268935158201a602c81f880ab009c02a8007070615040a981c9019a18240008aa71e0201ec54c405580fa001c0f78027006e088c908807301023c041c1804d019a054c2a0808f012e1c1c1b48fb10e2601542388685012a131c3fd849b00d203742d78315034e02142064097957e0fc4559408f8e060e640d6836300aa02543fd88c500d2126418a8a7f0e261a1416086f90ef61adc13e881281033c041c1804d019a054c55b807b80d603742d780de80e7000456980b515b500de00387e7004f01cc01b802702e62a8455291091485009e01b807300f6014456a803700e6009c03dc5530002194456f8a5315c201241be808f01b2008449a886d05062b02039c007006e01cc03d86091ca602040288ad9155e020c56a407b80022b7c5708007000218247298083156901ce0608a7b00e602040f7807a810305cc5508083154901ee0608a7b1e021c0c3778553035a009c5678ac715ba2af438384bd0f32052419480550d0a109437c86b7093221cc89540278182009c53d4073818229ec377800115be2a9c57080070106008427e839907062ad4436920702a241440b68ac103de173c42d8aca806f00dc003856f1d4e1d2417e81f8806f0b6c0034027804220dc435401d8626291a004c7ab06da497c03d813e800b14a42a98055018e0282000c009000211040824001804e0124039800506fa1c2c2b78081075a196c2d288a5049641d431a86251f6e00dc2bf882f0be6000400e850521950206013804900e615bc0028f1900e6001452a80970102)) (q (ReplayFast.packedGroup 6 0x46dc013c29f013d007e000800d0e7e07d40f2918f0e02007c5c28af7004e2dfc2da8b55000200ac18087e51671009e000852f0e7e1c045bc802716de10443fb88c505aa146a013c00105d2099c59c829f1649007e0fa801f000231fa00fc1e503ea003400f85b50e7e009401480010e7e0da43808039054e00ac180872f0d6e06f464b402580022e8a00fc00103ea007c0128dbf181200bc0138d6a805f00041b48701054e00ac3978d1310de335a013c42302190096000918f0002070c0138c0f1b6a33744378024804f000434781430916008401380ad223e416c6b487b3063d009e0008c0117be155411d831e803f00040fa801f181e36d46d58dbf05d2009682d84211a31007e000801f1b4a0ba41338d13053e335a00fc0010e7e050c347802517ee007c2d58d5e804b0ba41338021000215ac679829f1961008639f85aa801b07d401d81e5000200840fa8011109a07d40068021006e00cc88480011b7e30246d88da5008a099c0178cd6801b000401081f5002200345c58dcf000200446a58001002237246e1848b0e0606ac2ab8dbb0f9a0a32006c1f50042079400085330e02463c0068d4d171a372c6de8dc50822009a006c001182a463c7d7800d008600d487b910901161ca48c28dbf007a1b0c0248d6b0652009201ac0010a661c046078c01006a3022021c0010a661c045c28b79006a2dfa006c0011f5e463c29983690e02277c5a38d471a7e2f4c6a0841109161fdc2dc87a9118a23543db882d1e3a073c11c9185003a003409e80f9093900d62088893102100860fa803b000200840fa8c870002079401b805508fe099c0588c7f01d200e400081e5065200cc5d1800103ca305401a802f004a325a01ac70708d200d4165804280ab0004633403780022d1c6a38d391a7e2f4c1338051005e3292010c1f5006e008401dc0010022321201ac55706ce06ac16384690d0621dc78e87fb058603ba010c00103ca305401090c3190e1c0429a836703563ebc045803b21ee3cfc0d483b31d2a00d42e49185017e0b0c3fd85dd007a186430a86890fe2225c3054021804201360008c86804300040f28c1506ce3ebc01090f70e5200f4024800103ca30540458329174600961b38025059901260008c38807b00043258c70804300040458faf00d60ca429a84a11a8e2f4c69f8ca502b600843e38877013e184c34283a521023b3c3d482331e3a032409c827100b6132201dc0011a8e2f4c7808d24807300046284025800240343db8c25004a03c400e403783ea00ce0008b0e805f155c38181ab0a6e05c4045904d11a23fc43e786cb23861afc270881f015e118407340278fee1b7a010c5330e0215640d684111d32235446b88d90fea1dd43de855703ae192c07d84de803b18144c040198002316a007c0011a020eec5f6400b8da21352004c04701c1001e0f88002800b00042ac816d00e2361a001ca7d0003001400c800300920df4125800b0012153400381b307562edc452850d085641d414c807f1c36041c309863324260004007801d0176397c911886723c90076125837d035e12aa007c019001628fa000c0010032000c003800500921434125800b075606cc1be8bb7114a10ac14c8e1b0c66484c17b80090a9a01d4109857710d623442e08ab6800300640018007000a0124286824b00160eac0d9837d176e229421582991c3618cc90986130012153400081d90aee21b4828800f097a00e2007c003000a002c00080751595001e001800b000a01d401b40038016001400380630066009c004854d0006003c43581e300422ab400e8ab0801f000c019802f004e14ac555839106ea00242a68005000e092c46885c1230a1bfc55486b70c820e94194800f017a0a648d1804d14b500ce0038003000a189c559402f8006000455a40278006006452240038016000a00ec53d0a5600f2001c01d0066009c01d8059001213f4003800500c614ac004854d000e000c0178391024a03f4320857708e23e4a017c01900aa01ca001c007000600bc56e4059800e00140318005003a00cc013803b14fe1c0c1b6852b035600242a6827900b20e440928fb121ee1c9c32084710bba134433786130f8e397c4628427103e114c05580e680b30074019800909fa00ec0138a7f00b2001c1b6852b15862b141ab886d0f5641443c0925f0e2640b44cb40598012040441d8fb080ab14f429580090a9a00f201dc0550076009c29580090a9a00cc00c80010ca214f401ec3d5007a00fa02ac03b003a002427e8007000600cc000802f1b8d00ee0198009004e00e400e84fd00aa001c00280630a9a00041b6852b00d207642bb886d01fa4144806878106721c4c342803a80ab006400080591b8d009e00e802700aa001c001802e80ab002427e8019149d00be1ea811b08f202747c98fb30809009e0198027005e001c00c800514960154524806386f21a5202ac01902563ec2020cab71e02297a00ec00b003900e60008ae0804f0064528401d804e0074020800908c621b4003803914fd0136083830c8083006451f40398a561eac92f9051201a21dc3c08685058600ea013c007003a14fc1c28027000900be00c800114a5007600c8005000200e4782801d00aa15442ba886b10da21d446887ab100201041b680090e7a416c2e080bb0eba001c08a900d0c2608948418d54803b) (q (ReplayFast.packedGroup 6 0xdc01c836907661fec826801d01e21ff43d58003004202040198263039d015e0118024805f008c0174037804600da028c1f700fd013e51f8a6f221229e2024ca5500e228fa009c65d0025011655d80fb153100de034806b00b100c602280370e7e015c03b873f0062195c3394045865e00de0f681f3006600040118037001a019c02c806500c6447c022404783da00ca017c025005e01340288048806f011c00785b5012600da023c00107e6024c04140298cba38fc009402383ca000a010c4850902000a00fc3e70ca6063a00ac6fb0a02005402780b680271bf437d80910ce5002e014808b0059002604b80030aca297c2b08a7b0eaa0024563800b02da2adc194801308fa017404386708027003c01080030aca297c2b08a7b001605b455b8009158e1dac0dc8755003e02ec07581cf0f524134009814e803f000c5628ac30822002c00780210a6e159452f856315960e7438181ad0ac229ec2a5801f039e1ea482688d1103e1f3c27084d30e56116c02f401f9586003c01085370006159452f856114f6002c0b68ab70eaa002456385050a1e0314544801f23f21894030401f80062b140048ac70ed6158c565856514be008c00f82790c9603ec0888fa90af6021a00fca8900061d5400f40239512000c5628ac308220024563876b0eaa158453d85631596159452f842f1012007e54d80138af601f2005c00f0042002c55583750a6e06e40018009158e159452f856315960e742b08a7b158a152c28789011fe245a43db87bd02721eac82888d90baa073c34280bb0e2e184c3868ac30de2007c0428a9a801700241438ac68013000c2b08a7b0916159452f81ad158a158c565854b001e0084004801300163fc43db87b90b721dcc03a400b8012003c01080030afa158453d848b0ac62b2c2b28a5f035a2b142a5816d156e0ca400587b70f7216e43b9807b09ca1adc37d400b8006159452f856114f605b455b832902c6004c2bd857d000e2924298848b0ac62b2c38181ad158a152c3e7814f08aa0e9428185e10f6601f482d86f100162aaa009c009001e0084001857b0afa158453d84a1000e2924298848b0ac62b2c381856514be06b4562854b12020254011816b02ce05b43fa8503156e1edc3d983290f9e3c7482d901b01ea050400940098006158453d84a1000e2924007802106ea15ec298848b0aca297c2b18acb073a1c0c0d68ac50a9600247f891690f6e1efc25787ab20a20a340e78717011e2b0a004c00f000615ec2be856114f62b142b18acb0aca297c0b684db156e49fc1948a9b11121bec36d80150a3a0022011c003158a1044561800f0af615f4563856114f6158c565856514be152c04a816302da2adc194807b205e008c18786b70da249fc0238009089e2a6a03dc39d08be1174271807a812b0e741fe8fcb0d6e0a42043c0030ac229ec32085631596159452f8177156e15f4562850f0ed6025435b927f153619542158087034241a204ac0030ac62b2c2b28a5f0afa2b14007802101362a6c04a927e8137195432c826c812b000c2b28a5f035a158453d8ac50a96144429c86411536053c07d87b70f761efc3d58775012a2b0c22580bb039e025e0038a48812b104418f84dd08dd021e85080870ba9024633e8178810f17ac103407194e6197c54040318e7e00c202bc73f00e100361d8800c8043008456440178a6e124a000c0010a5a00043a086d50522038a000c819000209ec0fc800700032034000801700ae1b5439f826702460a6c3798341069a02947d6862f0cca3ccc2074001800209ec00c4001800200ea011c5f5010e008a005c51d06461d540468e3f0016113a047c0bb0c6d0236283926e809715843f4400f8e2200e43348711001e00e200ac5a31395003e0478631001e0054352869900960f0200ac1a51111003e047862b011a1d24007840d081e3ecc2cf80150d32401c0599216811f02343a48674811b19943888039090e44dc0478753011a47f2047c6650e2216a401c408d8d46212a042c755090219a406b851f0cea160c4e58dd70c6a0f8a041c00d03f102060f6800680ff07cc001403d86d20dcc01e4039802200e203ec51f085619ca008c011000501ee7b487ce80f300e401d803301160152025c4810bda17ac126862c80571c0c380802a806f011401b80652212012a007c561001d01d622884e680e7171c33a400583da0012038c6cd0d3a1bd2000c00107a50046000801080df0004861406b80023052034c0011ae5019e0008d5680cb00046c740638002365202dc00117ed01660008bec809700046cd4045800234c2021c001177100f60008cbe8077000461240398002321201bc00116c500d60008d68805f0004638402d800236b2015c0011b9d00a60008ce2804f10ac1ad8298804300040fa8d9a801f14ec3a58584800b000400681e517da00446cd87011a622d8c1b68d951a020e640078005197e090c010804b1aad007e20880fb0ab214dc38081ab01863f52002c0011a0236545f680211aae00040088d9b0e7e099c6be8005091600a46c7400f801a0794007400d83ea00ec00081f503ca463c380800d003e2d1c0008bd31a8e1cfc01585b51a4a24d43db87ab00520004652877f004d00ae0008d3f1a8e1cfc6a0802b194a099c016402b8002122c2ac802b1a4a24d43df828d004f34e417480268057) (ReplayFast.packedGroup 5 0x6000400d8a7a8007006c0078a7f002e00240018723002629d42998005118a1c1c4688a6d080e0e5a002c00d06d2008438987150d0a184c013866b062a19041354003801a00540058009002629d40038021002e24d40018a5315820b241948027200e1a1403e8a9503a237da001c559130224d40108011000a008c00080450006448c0398500802f002c52a4015801629540068559035a1efc380801314ea001c00a8a53149a381c00c4015804200b43db801314ea005400c8adf003a005a00cc011004a29e200ac559035a1edc3d587bf0916416c18f801f155e0cbc34280268013004c53a800700a2292400481ab002a2b2c00c800b004a297c5638559091600a43df831f158900a652f8023029d0056028800900020084006800b004a01041948015004d007e1ba81ab0a661eac82885b9038210a438b401380260084006832f0051004e0078a7f0026001c010803f147d004e0078007009e29fa000c0210002003433a40018002003437e85c5002500060cd800b00a2006c040800d0056000418a86b70091000e00f8002805b0234001402b8096000a013c889000500963ca800280471f4c001401d8a72000a00dc1f5000500663a280028023158c001400d8eaa000a005c1e9000500162c28003801600bc0028003004218f40184005801a0004001807f00160012006c02f0017000c0f98023000600840058257003a009432a8659001a032c01080531bae006a006c0030042002c12b801d004600640068011010201e2006c06d01120032012c00b004219ba011c021001619bc00180210016095c00e86590dba0e9412e83290b12227c37c82b900a6172c013400b80060084005871f03e60072005c00b000607cc00c400b8006009411a82330652002c1d2802109f20844065869f057202642c48dd48017009411a83a500060204005806d095a003415c85888017020401991b70072184c1948035118a00b4011800b210200aa016d1b70652008c016908100b500d600187c7008d009619480250db6196405e4025874a00d401280370dba02f201bc3a5006a0084012829513fe0d6a01ac6d1224d0096320800303e646dc01c8613004612b4108803d004a013422680548057022c021401d80b2015c017803900320204019802b003a413401d402b803200dc01c802f00ae016404080330c0a00ec015804d1fda00d201dc7a9118a05c40e787c70176184c0378857007500ae07a80f9010200cc29b81ad06d20044015904d11a2225c0e9804d1fda1b2c8e186470c86118440f84e10cf604cc0ba87a10aba12542cb81410d16388a02cc01900ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31769 : (runProg 6 (evenMask 217) (s31769,get4 s31769 0) p31769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h60 h64 h76 h80 h84 h100 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7540 u116 116),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1851 100),(R Z5287 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z6008 u116 116),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4798 u8 8) u20 20) u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R Z5406 u20 20) u84 84),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u113 Z2933 113),Z6200,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,(R Z4005 u8 8),Z329,Z329⟩,⟨Z1383,(R (R Z5075 u20 20) u84 84),Z1383,Z1383⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z5537,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6550,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4256 u20 20) u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),Z5176,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2477 80),Z5724,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3353,(R Z6707 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,Z7725,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z4648 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z5319 u20 20) u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2762 120),Z6040,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u100 Z180 100),Z3824,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z4819 u8 8),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2136,(R Z5435 u103 103),Z2136,Z2136⟩,⟨Z2979,Z6262,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z388 80),(R Z4042 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u76 Z1442 76),Z5095,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2328 109),(R Z5590 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z6586,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4294 u20 20) u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z5795 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3424,(R Z7088 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z4753 u8 8),Z1042,Z1042⟩,⟨Z1966,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1966,Z1966⟩,⟨Z2787,Z6084,Z2787,Z2787⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1311,(R Z4848 u8 8),Z1311,Z1311⟩,⟨Z2182,Z5462,Z2182,Z2182⟩,⟨Z3017,Z6386,Z3017,Z3017⟩⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z5633,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3296 124),Z6624,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4352,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z5842,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z7307,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),(R Z4775 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1993,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1993,Z1993⟩,⟨(R Z2839 u103 103),Z6136,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,(R Z3983 u8 8),Z292,Z292⟩,⟨Z1353,(R Z4903 u8 8),Z1353,Z1353⟩,⟨Z2205,Z5498,Z2205,Z2205⟩,⟨Z3038,Z6442,Z3038,Z3038⟩⟩,⟨⟨Z510,Z4207,Z510,Z510⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z5678,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,(R Z6660 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z805 80),Z4463,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1756,Z5256,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z5964,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3559,Z7513,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7545 u64 64),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5293,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2694 49),Z6016,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1161,(R Z4802 u8 8),Z1161,Z1161⟩,⟨Z2083,(R (R Z5417 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2953,(R Z6212 u116 116),Z2953,Z2953⟩⟩,⟨⟨Z343,(R Z4015 u8 8),Z343,Z343⟩,⟨Z1407,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z5552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6560,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4263 u20 20) u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z5730 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3361,(R Z6953 u116 116),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7750 u108 108),(R u65 Z29 65)⟩,⟨Z936,Z4667,Z936,Z936⟩,⟨Z1934,(R (R Z5326 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2770,Z6058,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1260 29),(R Z4826 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2146,Z5442,Z2146,Z2146⟩,⟨(R u124 Z2986 124),(R Z6272 u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4048 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5101,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 Z2332 45),Z5599,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R Z6599 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4308 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1592 93),Z5208,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z5801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,Z7163,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,(R Z4757 u8 8),Z1065,Z1065⟩,⟨Z1973,(R (R Z5351 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2805,Z6092,Z2805,Z2805⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1323,(R Z4857 u8 8),Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z5479,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),Z6416,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4167,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5125,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2381,Z5641,Z2381,Z2381⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6634 u108 108),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z722,Z4388,Z722,Z722⟩,⟨Z1729,Z5229,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z5855,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,(R Z7314 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R Z4783 u8 8),Z1140,Z1140⟩,⟨Z1999,(R (R Z5388 u20 20) u84 84),Z1999,Z1999⟩,⟨(R u120 Z2880 120),(R Z6146 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z296,(R (R (R Z3987 u8 8) u20 20) u84 84),Z296,Z296⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨Z2212,Z5521,Z2212,Z2212⟩,⟨Z3051,(R Z6510 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z528,Z4217,Z528,Z528⟩,⟨(R u29 Z1504 29),(R Z5157 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R Z5682 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,(R (R Z6670 u64 64) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4519,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1783,Z5261,Z1783,Z1783⟩,⟨Z2600,Z5978,Z2600,Z2600⟩,⟨Z3581,Z7523,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7553 u116 116),(R u1 Z16 1)⟩,⟨(R Z904 u20 20),Z4615,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u45 Z1873 45),Z5301,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3799,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1193,(R Z4807 u8 8),Z1193,Z1193⟩,⟨(R u45 Z2095 45),(R Z5423 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2966,Z6224,Z2966,Z2966⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4020 u8 8) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1411,(R (R Z5086 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z5566,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z6568 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z557,(R (R Z4271 u20 20) u84 84),Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z5736,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3378,Z7029,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R (R Z7781 u64 64) u108 108),Z35⟩,⟨(R Z960 u20 20),Z4687,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1941,(R (R Z5331 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u120 Z2774 120),Z6068,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z218,Z3850,Z218,Z218⟩,⟨(R u93 Z1281 93),(R Z4831 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5449,Z2156,Z2156⟩,⟨Z2990,Z6350,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4127 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5106,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u45 Z2336 45),Z5603,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,(R Z6608 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4316,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z5818 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7204,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z4766 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1978,(R (R Z5358 u20 20) u84 84),Z1978,Z1978⟩,⟨(R Z2812 u56 56),(R Z6099 u64 64),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1332,(R Z4874 u8 8),Z1332,Z1332⟩,⟨Z2192,(R Z5483 u103 103),Z2192,Z2192⟩,⟨(R u124 Z3029 124),(R Z6424 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4187,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1492 93),Z5131,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5654,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3305 120),(R Z6643 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4413,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1735 u36 36),(R Z5239 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2574 u116 116),Z5890,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4787 u8 8) u20 20) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,(R (R (R Z5392 u20 20) u84 84) u103 103),Z2030,Z2030⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6154,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z300,(R Z3994 u8 8),Z300,Z300⟩,⟨Z1363,(R Z5065 u103 103),Z1363,Z1363⟩,⟨(R Z2236 u108 108),Z5526,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3091 124),Z6534,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4231,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),Z5163,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z5696,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3332,Z6676,Z3332,Z3332⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4531,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1788 u36 36),Z5267,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2615 113),Z5992,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R Z7532 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7625,(R u65 Z21 65)⟩,⟨Z926,(R Z4627 u103 103),Z926,Z926⟩,⟨(R u45 Z1886 45),(R (R Z5313 u20 20) u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2751,Z6030,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z172 76),Z3813,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),(R Z4814 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),Z5429,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2973 124),Z6242,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4028 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5090,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2323 109),Z5572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z6578 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4285 u20 20) u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2504 49),Z5742,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7825 u108 108),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z4729,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1948,(R (R Z5335 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2778,(R Z6076 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z244,Z3855,Z244,Z244⟩,⟨(R u93 Z1293 93),(R Z4840 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,(R Z5456 u103 103),Z2161,Z2161⟩,⟨Z3011,(R Z6375 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,⟨(R u29 Z1473 29),Z5110,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z5620,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3292 120),Z6616,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z671,(R Z4338 u103 103),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5217,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5827 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7209 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1098 24),(R Z4770 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1984,(R (R Z5367 u20 20) u84 84),Z1984,Z1984⟩,⟨(R u120 Z2820 120),Z6118,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨Z1347,(R (R Z4881 u8 8) u103 103),Z1347,Z1347⟩,⟨Z2198,Z5492,Z2198,Z2198⟩,⟨(R u124 Z3033 124),Z6432,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4196,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),Z5137,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z5661,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R (R Z6652 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z755 80),Z4441,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u100 Z1751 100),Z5249,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2578 49),Z5956,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R Z7495 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R (R Z4792 u8 8) u20 20) u84 84),Z1148,Z1148⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z5398 u20 20) u84 84),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u49 Z2902 49),Z6172,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z318,(R Z4000 u8 8),Z318,Z318⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z5533,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z6542 u108 108),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨Z538,Z4250,Z538,Z538⟩,⟨(R u93 Z1528 93),(R Z5167 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z5718,Z2469,Z2469⟩,⟨Z3339,(R Z6686 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z827 80),Z4547,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u100 Z1801 100),Z5283,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6000,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3613,Z7536,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7542,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1857 100),(R Z5290 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2682 49),Z6010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R Z4799 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u100 Z2074 100),(R (R Z5407 u20 20) u84 84),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2942,Z6204,Z2942,Z2942⟩⟩,⟨⟨Z332,(R Z4006 u8 8),Z332,Z332⟩,⟨Z1394,(R (R Z5076 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z5540,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6552,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4258 u20 20) u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1534 93),Z5177,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2481 80),(R Z5725 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3355,Z6798,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7734 u108 108),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4651,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1924,(R (R Z5320 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z6046,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3825,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4820 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2138,Z5436,Z2138,Z2138⟩,⟨(R u124 Z2983 124),Z6264,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4043 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u124 Z1443 124),Z5096,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z5591,Z2329,Z2329⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4295 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1583 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z5796,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,(R Z7089 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4754 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,(R (R Z5345 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2801,Z6086,Z2801,Z2801⟩⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,⟨Z1317,(R Z4850 u8 8),Z1317,Z1317⟩,⟨(R Z2183 u108 108),Z5463,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,Z6410,Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4159 u103 103),Z478,Z478⟩,⟨(R u93 Z1485 93),(R Z5119 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z5636,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),(R Z6626 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z696,Z4374,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5226,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2548,Z5845,Z2548,Z2548⟩,⟨Z3489,Z7310,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R (R Z4776 u8 8) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1995,(R (R Z5383 u20 20) u84 84),Z1995,Z1995⟩,⟨(R u120 Z2868 120),Z6138,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z293,(R Z3984 u8 8),Z293,Z293⟩,⟨Z1354,(R (R Z5057 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2209,Z5502,Z2209,Z2209⟩,⟨Z3042,(R Z6448 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨(R u29 Z1501 29),Z5143,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z5679,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,(R Z6662 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z806 80),Z4487,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1763,Z5257,Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z5966,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3566,Z7514,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7546 u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z883,Z4602,Z883,Z883⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5296,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2708 113),Z6018,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1164,(R Z4804 u8 8),Z1164,Z1164⟩,⟨(R u45 Z2084 45),Z5419,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2963,Z6214,Z2963,Z2963⟩⟩,⟨⟨Z347,(R Z4016 u8 8),Z347,Z347⟩,⟨Z1408,(R (R Z5081 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z5557,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6564,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4266 u20 20) u84 84),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5185,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),(R Z5731 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,(R Z6991 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7753 u64 64) u108 108),(R u65 Z30 65)⟩,⟨(R Z957 u20 20),Z4668,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1936,(R (R Z5327 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u120 Z2771 120),Z6060,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1261 29),(R Z4827 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z5443,Z2150,Z2150⟩,⟨(R u124 Z2987 124),Z6274,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,⟨(R u76 Z1451 76),Z5102,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2333 45),(R Z5600 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,(R Z6600 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4310 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5209,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z5802,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z7165,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z4759 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,(R (R Z5352 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2807,Z6094,Z2807,Z2807⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨Z1327,(R Z4858 u8 8),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z5480,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3024 u60 60),Z6418,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4171,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5127,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z5645,Z2382,Z2382⟩,⟨(R u124 Z3302 124),(R Z6636 u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z724,(R Z4392 u103 103),Z724,Z724⟩,⟨Z1730,Z5233,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z5856,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,(R Z7370 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1141,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1141,Z1141⟩,⟨Z2001,(R (R Z5389 u20 20) u84 84),Z2001,Z2001⟩,⟨(R u120 (R Z2887 u116 116) 120),(R Z6148 u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z297,(R (R (R Z3988 u8 8) u20 20) u84 84),Z297,Z297⟩,⟨Z1358,Z5061,Z1358,Z1358⟩,⟨Z2229,Z5523,Z2229,Z2229⟩,⟨(R u124 Z3079 124),(R Z6512 u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z530,Z4219,Z530,Z530⟩,⟨(R u29 Z1505 29),Z5158,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z5688,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3327,(R (R Z6671 u64 64) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z812 80),(R Z4523 u103 103),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1784,Z5262,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z5980,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3582,(R Z7525 u116 116),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7555 u116 116),(R u1 Z18 1)⟩,⟨(R Z906 u20 20),Z4619,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1879 45),Z5302,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R Z6026 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3800,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1195 u88 88),(R Z4811 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2096 45),Z5424,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2967 u60 60),Z6228,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4023 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1412,(R (R Z5087 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z5567,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z6570,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z564,(R (R Z4278 u20 20) u84 84),Z564,Z564⟩,⟨(R u29 Z1564 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z5737,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,Z7039,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,Z7789,(R u1 Z36 1)⟩,⟨Z979,Z4691,Z979,Z979⟩,⟨Z1943,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1943,Z1943⟩,⟨(R u120 Z2775 120),Z6070,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3852,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z4836 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z5452,Z2157,Z2157⟩,⟨Z2991,Z6362,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4128 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1468 29),(R Z5107 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z5606,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,Z6610,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4325,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5214 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z5821 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z7205,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z4767 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1980,(R (R Z5364 u20 20) u84 84),Z1980,Z1980⟩,⟨(R u120 Z2815 120),Z6106,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1341,(R Z4875 u8 8),Z1341,Z1341⟩,⟨Z2193,(R Z5486 u103 103),Z2193,Z2193⟩,⟨(R u124 Z3030 124),(R Z6426 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4190 u20 20) u84 84),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1493 93),Z5132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R Z5655 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3306,(R Z6644 u108 108),Z3306,Z3306⟩⟩,⟨⟨(R Z747 u16 16),Z4414,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1736 u36 36),Z5242,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2575,(R Z5926 u108 108),Z2575,Z2575⟩,⟨Z3521,Z7492,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,⟨(R Z1145 u88 88),(R (R (R Z4788 u8 8) u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,(R (R (R Z5395 u20 20) u84 84) u103 103),Z2032,Z2032⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6156,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z314,(R Z3995 u8 8),Z314,Z314⟩,⟨Z1364,Z5066,Z1364,Z1364⟩,⟨(R Z2237 u108 108),Z5527,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),Z6536,(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z535 u12 12),Z4232,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1509 29),Z5164,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),Z5701,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,Z6678,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4535,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1789 u36 36),(R Z5277 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2616 113),Z5994,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7533 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7705 u108 108),(R u65 Z22 65)⟩,⟨Z927,(R Z4628 u103 103),Z927,Z927⟩,⟨Z1894,(R (R Z5314 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2752,Z6034,Z2752,Z2752⟩⟩,⟨⟨(R u100 Z174 100),Z3816,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1199 u88 88),(R Z4815 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z5430,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),Z6244,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z383,(R Z4030 u8 8),Z383,Z383⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5091,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z5575,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,(R Z6580 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4287 u20 20) u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z5745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,Z7085,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7835 u116 116),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4731,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1960,(R (R Z5338 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2779,(R Z6078 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z247,Z3856,Z247,Z247⟩,⟨Z1304,(R (R Z4841 u8 8) u103 103),Z1304,Z1304⟩,⟨Z2170,Z5457,Z2170,Z2170⟩,⟨Z3012,(R Z6378 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,⟨(R u29 Z1475 29),Z5113,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z5623,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,Z6618,Z3293,Z3293⟩⟩,⟨⟨Z688,(R Z4340 u103 103),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5830 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z7213,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1099 24),(R Z4771 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1987,(R (R Z5368 u20 20) u84 84),Z1987,Z1987⟩,⟨(R u120 Z2822 120),Z6120,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1348,(R (R Z4882 u8 8) u103 103),Z1348,Z1348⟩,⟨Z2199,Z5493,Z2199,Z2199⟩,⟨(R u124 Z3034 124),Z6434,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z502,Z4197,Z502,Z502⟩,⟨(R u93 Z1497 93),Z5139,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2396 45),Z5662,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3318,(R Z6654 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z758 80),Z4443,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u100 Z1752 100),(R Z5250 u103 103),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2579 49),Z5958,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,Z7497,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1149 24),(R (R (R Z4793 u8 8) u20 20) u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u100 Z2069 100),(R (R Z5401 u20 20) u84 84),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u49 Z2907 49),Z6184,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z320,(R Z4002 u8 8),Z320,Z320⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨Z2241,(R Z5534 u103 103),Z2241,Z2241⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),(R Z6544 u108 108),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4251,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1530 93),(R Z5170 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),Z5719,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3342,(R Z6688 u64 64),Z3342,Z3342⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z5284,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z6002 u108 108),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨Z3614,Z7537,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7543,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4596,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5291 u103 103),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u49 Z2687 49),Z6012,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),(R Z4800 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z5410 u20 20) u84 84),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z2946,(R Z6208 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z334,(R Z4007 u8 8),Z334,Z334⟩,⟨Z1395,(R (R Z5077 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z5541,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6554,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4261 u20 20) u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1535 93),Z5178,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u108 108),(R Z5726 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7740 u64 64),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4652,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1927,(R (R Z5322 u20 20) u84 84),Z1927,Z1927⟩,⟨(R u120 Z2764 120),Z6050,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3830,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4824 u8 8),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2139,Z5438,Z2139,Z2139⟩,⟨(R u124 Z2984 124),(R Z6268 u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4044 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u76 Z1445 76),Z5097,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2330 45),Z5593,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),Z6592,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4306 u20 20) u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5797,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3428,Z7091,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),(R Z4755 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1971,(R (R Z5347 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2802,Z6088,Z2802,Z2802⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1321,(R (R Z4851 u8 8) u103 103),Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R Z5473 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3021 u60 60),Z6412,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4163,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z5637,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3298 120),(R (R Z6630 u108 108) u116 116),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 Z708 80),Z4379,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5846,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7311,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z4777 u8 8),Z1114,Z1114⟩,⟨Z1996,(R (R Z5384 u20 20) u84 84),Z1996,Z1996⟩,⟨(R u120 Z2869 120),(R Z6142 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z294,(R (R (R Z3985 u8 8) u20 20) u84 84),Z294,Z294⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2210,Z5508,Z2210,Z2210⟩,⟨Z3043,Z6496,Z3043,Z3043⟩⟩,⟨⟨Z524,Z4210,Z524,Z524⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z5680 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3324,(R Z6664 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4491,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z5968,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3570,(R Z7515 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R Z7548 u108 108),(R u1 Z14 1)⟩,⟨Z900,Z4603,Z900,Z900⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5297,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2713 113),Z6020,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3795,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1165,(R (R Z4805 u8 8) u103 103),Z1165,Z1165⟩,⟨(R u45 Z2089 45),Z5420,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2964,Z6216,Z2964,Z2964⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4017 u8 8) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1409,(R (R Z5082 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z5559 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R (R Z4269 u20 20) u84 84),Z550,Z550⟩,⟨(R u29 Z1555 29),Z5186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z5732,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z7009 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7761,(R u65 Z31 65)⟩,⟨(R Z958 u20 20),Z4671,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1937,(R (R Z5328 u20 20) u84 84),Z1937,Z1937⟩,⟨(R u120 Z2772 120),Z6062,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1266 29),(R Z4829 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2151,(R Z5446 u103 103),Z2151,Z2151⟩,⟨(R u124 Z2988 124),Z6278,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1452 124),Z5103,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2334 45),Z5601,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z6604 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4311 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5210,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z5810,Z2522,Z2522⟩,⟨Z3454,Z7174,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z4760 u8 8) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R (R Z5354 u20 20) u84 84),Z1975,Z1975⟩,⟨(R Z2810 u56 56),Z6096,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1328,(R (R Z4868 u8 8) u103 103),Z1328,Z1328⟩,⟨Z2189,(R Z5481 u103 103),Z2189,Z2189⟩,⟨(R u124 Z3026 124),Z6420,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z491,Z4183,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5646,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3303 124),(R Z6638 u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z741,Z4395,Z741,Z741⟩,⟨(R Z1733 u36 36),Z5234,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2557 113),Z5862,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4785 u8 8) u20 20) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2002,(R (R (R Z5390 u20 20) u84 84) u103 103),Z2002,Z2002⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6150,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z298,(R Z3991 u8 8),Z298,Z298⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨Z2232,(R Z5524 u103 103),Z2232,Z2232⟩,⟨(R u124 Z3082 124),Z6514,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z531,Z4227,Z531,Z531⟩,⟨(R u29 Z1506 29),Z5159,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),Z5691,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3330,(R (R Z6672 u64 64) u116 116),Z3330,Z3330⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4525,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1786 u36 36),Z5263,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2613 113),Z5988,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3585,Z7529,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R (R Z7556 u64 64) u116 116),(R u65 Z19 65)⟩,⟨(R Z907 u20 20),Z4620,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1880 45),Z5306,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2742,(R Z6027 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3810,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R Z1196 u88 88),(R Z4812 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,Z5425,Z2107,Z2107⟩,⟨(R Z2968 u60 60),(R Z6230 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4024 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z5570,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z6572,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2500 49),Z5738,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3384,Z7054,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z7810,(R u1 Z37 1)⟩,⟨Z980,Z4703,Z980,Z980⟩,⟨Z1945,(R (R Z5333 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u120 Z2776 120),Z6072,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3853,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R Z4837 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z5453,Z2158,Z2158⟩,⟨Z2997,Z6366,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5108,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z5607,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z6612,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),Z5215,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R Z5823 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z7206,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R (R Z4768 u8 8) u20 20) u84 84),Z1095,Z1095⟩,⟨Z1981,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1981,Z1981⟩,⟨(R u120 Z2817 120),Z6108,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z1342,(R (R Z4876 u8 8) u103 103),Z1342,Z1342⟩,⟨Z2194,(R Z5487 u103 103),Z2194,Z2194⟩,⟨(R u124 Z3031 124),(R Z6428 u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4191 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),Z5133,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),Z5656,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6648 u108 108),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4415,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u100 Z1749 100),Z5245,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2576 49),Z5935,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1146,Z1146⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z5396 u20 20) u84 84) u103 103),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6164,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z315,(R Z3996 u8 8),Z315,Z315⟩,⟨Z1368,Z5067,Z1368,Z1368⟩,⟨(R Z2238 u108 108),Z5530,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6538,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4247,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),(R Z5165 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5707,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,Z6680,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4545,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u100 Z1799 100),Z5278,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,Z7534,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R (R Z7712 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z928,(R Z4641 u103 103),Z928,Z928⟩,⟨(R u109 Z1905 109),(R (R Z5315 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6036,Z2754,Z2754⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3818,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1200,(R Z4817 u8 8),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),Z6256,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4031 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5093,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z5576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z6582,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4289 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1569 29),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z5746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,Z7844,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R Z4751 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1962,(R (R Z5339 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2780,(R Z6080 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z255,Z3857,Z255,Z255⟩,⟨Z1307,(R Z4842 u8 8),Z1307,Z1307⟩,⟨Z2179,Z5458,Z2179,Z2179⟩,⟨Z3015,Z6382,Z3015,Z3015⟩⟩,⟨⟨Z466,Z4147,Z466,Z466⟩,⟨(R u29 Z1476 29),Z5114,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),(R Z5625 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3294,Z6620,Z3294,Z3294⟩⟩,⟨⟨Z689,Z4341,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5221,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5831 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R (R Z7277 u64 64) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1105,(R Z4772 u8 8),Z1105,Z1105⟩,⟨Z1989,(R (R Z5371 u20 20) u84 84),Z1989,Z1989⟩,⟨Z2828,Z6130,Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z3979 u8 8),Z290,Z290⟩,⟨Z1350,(R Z4887 u8 8),Z1350,Z1350⟩,⟨Z2203,Z5494,Z2203,Z2203⟩,⟨(R u124 Z3035 124),Z6436,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z503,Z4199,Z503,Z503⟩,⟨(R u93 Z1498 93),(R Z5140 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),Z5673,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3319,(R Z6656 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z776,Z4447,Z776,Z776⟩,⟨(R u100 Z1753 100),Z5251,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2586 49),Z5960,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3550,(R Z7500 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u120 Z2070 120),(R (R Z5402 u20 20) u84 84),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2921 113),Z6192,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4003 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,(R (R Z5073 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2243,Z5535,Z2243,Z2243⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),(R Z6546 u116 116),(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4252,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1531 93),(R Z5171 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),Z5720,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3351,Z6692,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1845 100),(R Z5285 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z6004 u108 108),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨Z3615,(R Z7538 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7544,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4599,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5292,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2693 49),Z6014,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R Z4801 u8 8),Z1160,Z1160⟩,⟨(R u120 Z2076 120),(R (R Z5411 u20 20) u84 84),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2952,(R Z6210 u116 116),Z2952,Z2952⟩⟩,⟨⟨Z340,(R Z4008 u8 8),Z340,Z340⟩,⟨Z1406,(R (R Z5079 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z5551 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6556,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4262 u20 20) u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1536 93),Z5181,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),(R Z5727 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7747 u64 64),(R u65 Z28 65)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨Z1928,(R (R Z5325 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2769,Z6052,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z4825 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2140,Z5441,Z2140,Z2140⟩,⟨(R u124 Z2985 124),(R Z6270 u116 116),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4047 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u124 Z1446 124),Z5100,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),Z5596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),Z6595,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4307 u20 20) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1591 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z5800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3430,Z7093,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z61,Z3712,Z61,Z61⟩,⟨(R u29 Z1051 29),(R Z4756 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1972,(R (R Z5350 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2804,Z6090,Z2804,Z2804⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,(R Z4852 u8 8),Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z5474,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3022 u60 60),Z6414,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z486 76),Z4164,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z5638,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3299 120),(R (R Z6632 u108 108) u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z715,Z4386,Z715,Z715⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z5852,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,Z7312,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,(R Z4782 u8 8),Z1138,Z1138⟩,⟨Z1998,(R (R Z5385 u20 20) u84 84),Z1998,Z1998⟩,⟨(R u120 Z2874 120),(R Z6144 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z295,(R (R (R Z3986 u8 8) u20 20) u84 84),Z295,Z295⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨Z2211,Z5516,Z2211,Z2211⟩,⟨Z3044,Z6504,Z3044,Z3044⟩⟩,⟨⟨Z525,Z4211,Z525,Z525⟩,⟨(R u29 Z1503 29),Z5147,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z5681 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,(R Z6666 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4507,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1782,(R Z5260 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z5974,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,(R Z7516 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7551 u64 64) u108 108),(R u1 Z15 1)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5298,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2719 113),Z6022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3797,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1167,(R Z4806 u8 8),Z1167,Z1167⟩,⟨(R u45 Z2090 45),Z5422,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,Z6220,Z2965,Z2965⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4019 u8 8) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,(R (R Z5083 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z5564 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6567 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,(R (R Z4270 u20 20) u84 84),Z554,Z554⟩,⟨(R u29 Z1556 29),Z5192,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z5733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,(R (R Z7021 u64 64) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7769 u108 108),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z4675,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1940,(R (R Z5329 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u120 Z2773 120),Z6066,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3849,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1278,(R (R Z4830 u8 8) u103 103),Z1278,Z1278⟩,⟨Z2152,Z5447,Z2152,Z2152⟩,⟨Z2989,Z6284,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4126 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5104,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2335 45),Z5602,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,(R Z6606 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4314,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1595 93),Z5211,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z5816,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z7202,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R Z4761 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1976,Z1976⟩,⟨(R Z2811 u56 56),(R Z6098 u64 64),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1330,(R Z4869 u8 8),Z1330,Z1330⟩,⟨Z2191,(R Z5482 u103 103),Z2191,Z2191⟩,⟨(R u124 Z3028 124),(R Z6422 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4184,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1491 93),(R Z5130 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),Z5652,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3304 120),(R Z6640 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z742,Z4402,Z742,Z742⟩,⟨(R Z1734 u36 36),Z5238,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2558 113),Z5868,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4786 u8 8) u20 20) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2003,(R (R (R Z5391 u20 20) u84 84) u103 103),Z2003,Z2003⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6152,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z299,(R Z3992 u8 8),Z299,Z299⟩,⟨Z1360,Z5064,Z1360,Z1360⟩,⟨Z2235,Z5525,Z2235,Z2235⟩,⟨(R u124 Z3085 124),Z6516,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4228,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),Z5160,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5692,Z2435,Z2435⟩,⟨Z3331,Z6674,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4527,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1787 u36 36),Z5266,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2614 113),Z5990,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3586,Z7531,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7565 u64 64),(R u65 Z20 65)⟩,⟨Z908,(R Z4623 u103 103),Z908,Z908⟩,⟨(R u45 Z1885 45),Z5312,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2743,(R Z6028 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3811,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R Z1197 u88 88),(R Z4813 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z5426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z6232 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z380,(R Z4027 u8 8),Z380,Z380⟩,⟨Z1414,Z5089,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z5571,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z6576 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4284 u20 20) u84 84) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1566 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z5741,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R (R Z7822 u64 64) u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4707,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1946,(R (R Z5334 u20 20) u84 84),Z1946,Z1946⟩,⟨Z2777,(R Z6074 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z4838 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z5455,Z2159,Z2159⟩,⟨Z2999,Z6368,Z2999,Z2999⟩⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,⟨(R u29 Z1472 29),Z5109,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z5618,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3291 124),Z6614,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5826 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z7207,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1096 24),(R Z4769 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1983,(R (R Z5366 u20 20) u84 84),Z1983,Z1983⟩,⟨(R u120 Z2818 120),Z6114,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,⟨Z1343,(R (R Z4877 u8 8) u103 103),Z1343,Z1343⟩,⟨Z2197,Z5489,Z2197,Z2197⟩,⟨(R u124 Z3032 124),Z6430,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z500 76),Z4194,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),Z5136,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z5658,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z6651 u64 64) u108 108),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z750,Z4427,Z750,Z750⟩,⟨(R u100 Z1750 100),Z5246,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2577 49),Z5954,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3545,(R Z7494 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z2067 100),(R (R Z5397 u20 20) u84 84),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u49 Z2895 49),(R Z6166 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z317,(R Z3999 u8 8),Z317,Z317⟩,⟨Z1369,Z5068,Z1369,Z1369⟩,⟨(R Z2239 u108 108),Z5531,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6540,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4248,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),(R Z5166 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5717 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,Z6682,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4546,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u100 Z1800 100),Z5280,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z5998,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R Z7717 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R Z4643 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5318 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z6038,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z178 76),Z3823,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1203 24),(R (R Z4818 u8 8) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z5434,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6260,Z2978,Z2978⟩⟩,⟨⟨Z386,(R Z4032 u8 8),Z386,Z386⟩,⟨Z1440,(R Z5094 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z5586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z6584,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4292 u20 20) u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z5752,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3422,Z7087,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R (R (R Z4752 u8 8) u20 20) u84 84),Z988,Z988⟩,⟨Z1963,(R (R Z5343 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2785,Z6082,Z2785,Z2785⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨Z1310,(R Z4847 u8 8),Z1310,Z1310⟩,⟨Z2180,Z5459,Z2180,Z2180⟩,⟨Z3016,Z6383,Z3016,Z3016⟩⟩,⟨⟨Z476,Z4155,Z476,Z476⟩,⟨(R u29 Z1483 29),Z5116,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R Z5627 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6622,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4347,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z5838,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7285,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),(R Z4773 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1990,(R (R Z5372 u20 20) u84 84),Z1990,Z1990⟩,⟨Z2831,Z6134,Z2831,Z2831⟩⟩,⟨⟨Z291,(R Z3980 u8 8),Z291,Z291⟩,⟨Z1352,(R Z4888 u8 8),Z1352,Z1352⟩,⟨Z2204,Z5497,Z2204,Z2204⟩,⟨Z3037,Z6440,Z3037,Z3037⟩⟩,⟨⟨Z504,Z4204,Z504,Z504⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z5675,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R Z6658 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4449,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z5962,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3555,Z7512,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),(R (R (R Z4797 u8 8) u20 20) u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u120 Z2072 120),(R (R Z5403 u20 20) u84 84),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2927 113),Z6196,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4004 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,(R (R Z5074 u20 20) u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z5536,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3105,(R Z6548 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4254 u20 20) u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1532 93),Z5173,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2476 80),Z5723,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4590 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5286 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z6006 u116 116),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,⟨Z3618,(R Z7539 u108 108),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31769 ok31769)
