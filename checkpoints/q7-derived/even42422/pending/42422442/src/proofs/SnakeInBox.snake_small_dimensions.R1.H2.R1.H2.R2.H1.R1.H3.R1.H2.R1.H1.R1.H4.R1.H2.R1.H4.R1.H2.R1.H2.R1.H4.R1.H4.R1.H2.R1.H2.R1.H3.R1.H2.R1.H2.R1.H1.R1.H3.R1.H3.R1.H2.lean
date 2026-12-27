import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s14003 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13153992772) (lf 548869) (lf 548869)) (lf 8523358271) (lf 139104664330421) (lf 16912449603)) (node (lf 12282159239) (lf 100344827939109294114947140) (lf 3219847) (lf 117653516058654)) (node (lf 11342766245) (lf 1024093) (lf 3424599) (lf 819750793988456494)) (node (lf 65424633159703) (lf 136904835899593) (lf 138549404860446) (lf 13691125836))) (node (node (lf 1543577607) (lf 565315) (lf 136905775538359) (lf 138549404860512)) (node (lf 303139) (lf 14430134419) (lf 3195157) (lf 786462)) (node (lf 11068532865973856059404) (lf 193520556802128) (lf 3211625) (lf 954862083492184116)) (node (lf 35737953558569) (lf 68727060930605) (lf 98960543318068) (lf 1144031961552781398))) (node (node (lf 5167489029) (lf 117111747289221) (lf 1693419988130267192) (lf 819749693805658142)) (node (lf 125906229502117) (lf 65426780905495) (lf 3162411) (lf 810740298346299432)) (node (lf 1417385) (lf 7852564517) (lf 3219847) (lf 13422362688)) (node (lf 516157) (lf 62129856946281) (lf 100066497658934) (lf 16375570548))) (node (node (lf 10182981059645083369476) (lf 12101532530700077023300) (lf 14020088513050675216444) (lf 1135002771930857502)) (node (lf 8486285992611741450374) (lf 1827037) (lf 3408193) (lf 100067101294636)) (node (lf 64325255864341) (lf 15638257863) (lf 92369915805726) (lf 1117009263874179136)) (node (lf 4362575917) (lf 68727597867093) (lf 138546787123235) (lf 655372)))) (node (node (node (lf 1335429) (lf 4228243487) (lf 2023543) (lf 963886874261880899)) (node (lf 1515669) (lf 129757137707210) (lf 3326211) (lf 138546787123230)) (node (lf 3154485291) (lf 1826911) (lf 3318163) (lf 1144009971319963694)) (node (lf 135802102669479) (lf 7315742763) (lf 11275624488) (lf 14227996756))) (node (node (lf 11208417415) (lf 1614019) (lf 136905775308983) (lf 819747494782369822)) (node (lf 1351843) (lf 12544308438262509879364) (lf 3391773) (lf 17046683678)) (node (lf 1433647) (lf 106994141370981130044981282) (lf 3482023) (lf 12214337590)) (node (lf 66524816023605) (lf 139104127639757) (lf 954862082686738484) (lf 91269867290632))) (node (node (lf 25840603750407) (lf 12027664485213765386246) (lf 16712114361) (lf 954857684640038942)) (node (lf 30239724216359) (lf 1108007568553951430) (lf 3359023) (lf 1144006672785080360)) (node (lf 7717953587) (lf 16443613413) (lf 3506557) (lf 112157702848576)) (node (lf 1007679) (lf 1657386792662138960) (lf 524323) (lf 828752495148040200))) (node (node (lf 12147925125) (lf 13490503876) (lf 2089087) (lf 918833285130780702)) (node (lf 22542605918217) (lf 1827019) (lf 3522881) (lf 9371765739143089799212)) (node (lf 93091568025198314593337364) (lf 16577781927) (lf 107214061027358) (lf 1144031961552699456)) (node (lf 499765) (lf 68727329300533) (lf 13423370312) (lf 6125057705276382412822)))) (node (node (node (lf 2483101701) (lf 17114325175) (lf 69827109511223) (lf 1135023665269669972)) (node (lf 156134677839884) (lf 62128917192781) (lf 3514795) (lf 13690830878)) (node (lf 15772000427) (lf 8523604055) (lf 3473761) (lf 1116988373153349678)) (node (lf 9076653869361651925158) (lf 1941613) (lf 94568939257900) (lf 16643981408))) (node (node (lf 1188972292462395396) (lf 1613893) (lf 140204310323383) (lf 954855485616750622)) (node (lf 1351717) (lf 134705007206597) (lf 3522845) (lf 1135023662652096542)) (node (lf 11142112669538808283150) (lf 1990887) (lf 3252619) (lf 100063074844726)) (node (lf 12416639157) (lf 62129856929839) (lf 1116991674574110772) (lf 1044926383417786406))) (node (node (lf 3422724115) (lf 118210990497927) (lf 1040507) (lf 1135001672419213342)) (node (lf 56628003266567) (lf 1108007568553853078) (lf 3424565) (lf 92366493712424)) (node (lf 12148170899) (lf 16443547813) (lf 3408255) (lf 14362001472)) (node (lf 1548467) (lf 16577896691) (lf 116553870237760) (lf 11140382728))) (node (node (lf 1237015) (lf 15772262603) (lf 17114783967) (lf 1135006070465789982)) (node (lf 57727112241161) (lf 6510321749) (lf 3211591) (lf 1116987273641459756)) (node (lf 9002857885867424759956) (lf 66528037642341) (lf 112163272884254) (lf 136347495825472)) (node (lf 1024061) (lf 139104664576213) (lf 14227767331) (lf 8560036937906308562980)))) (node (node (node (lf 11074183301) (lf 1441187619047702584) (lf 69826975162455) (lf 1135024764781297750)) (node (lf 1288063580368977934) (lf 14430150867) (lf 3178765) (lf 112157702848542)) (node (lf 24741897609229) (lf 1585320401457348688) (lf 3162467) (lf 98962489475124)) (node (lf 9076653868811560468630) (lf 68727060930661) (lf 95668450885678) (lf 963886874932985940))) (node (node (lf 111062084173963) (lf 117111747322053) (lf 66528440393785) (lf 1134999473395925022)) (node (lf 55528894341157) (lf 1098999269653364884) (lf 3490079) (lf 136347495825438)) (node (lf 11142328850567594819598) (lf 8929278100447367282850) (lf 3449251) (lf 12214599734)) (node (lf 12416622761) (lf 69826438291503) (lf 100060054945846) (lf 15570526312))) (node (node (lf 5704425491) (lf 44535120453701) (lf 2089211) (lf 954858784151683102)) (node (lf 100617059360903) (lf 778323) (lf 3391803) (lf 810742495222071340)) (node (lf 1482805) (lf 7986864231) (lf 98966985793588) (lf 16912449600)) (node (lf 1466539) (lf 66528306159701) (lf 10939662400) (lf 13153894408))) (node (node (lf 47832447049751) (lf 59928820162629) (lf 2064632) (lf 1116992771199516702)) (node (lf 57728185999369) (lf 8389369941) (lf 3391829) (lf 11543511084)) (node (lf 1499191) (lf 62129453998121) (lf 117660831105054) (lf 109958679756872)) (node (lf 1564735) (lf 139104933028021) (lf 786499) (lf 101166210285606))))) (node (node (node (node (node (lf 548883) (lf 129755526299716) (lf 548883) (lf 548883)) (lf 4228309039) (lf 134705544077493) (lf 17046986878)) (node (lf 14429642887) (lf 1062970472097464516) (lf 3227907) (lf 6442975262)) (node (lf 15637749927) (lf 14832804045) (lf 3539287) (lf 819750796135940142)) (node (lf 93694038668630720082395158) (lf 1117020816129425608) (lf 138551552344094) (lf 138552156323916))) (node (node (lf 1543626759) (lf 581699) (lf 140204444672215) (lf 139646433230883)) (node (lf 319523) (lf 8929188018558074372242) (lf 3277077) (lf 917534)) (node (lf 11611234469) (lf 827459) (lf 3359083) (lf 98963563479092)) (node (lf 66524816023607) (lf 62129722466349) (lf 918833290969448500) (lf 136347495825504))) (node (node (lf 5167751181) (lf 8412634141899923931268) (lf 16712130805) (lf 94562295316510)) (node (lf 8412490009117514285188) (lf 12618104422856248672326) (lf 3244331) (lf 819747497601056808)) (node (lf 11678351528) (lf 15906709733) (lf 3375485) (lf 13690830912)) (node (lf 499763) (lf 62129856946257) (lf 1135007172595253302) (lf 738672804676943880))) (node (node (lf 12147925139) (lf 12101532530700077023240) (lf 14020088513050138345532) (lf 1144009971319816222)) (node (lf 8486322024707295297670) (lf 1810643) (lf 3440961) (lf 819749696624312364)) (node (lf 64324987297813) (lf 16040911047) (lf 94568939094046) (lf 117654187327552)) (node (lf 532541) (lf 68727597867061) (lf 139646432968739) (lf 15838576652)))) (node (node (node (lf 1335443) (lf 8523341871) (lf 66528440377431) (lf 116559172075604)) (node (lf 12349259924) (lf 129757137707204) (lf 3416479) (lf 13422362654)) (node (lf 7181033515) (lf 6510338135) (lf 3375457) (lf 11677728814)) (node (lf 135801968418983) (lf 109412288176133265261412394) (lf 954855490918711336) (lf 14362083414))) (node (node (lf 13356032135) (lf 1630403) (lf 140204310421719) (lf 92363272028190)) (node (lf 1368227) (lf 12544200348022960848916) (lf 3440925) (lf 116554675683358)) (node (lf 25841409253391) (lf 1892581) (lf 3391859) (lf 954863182198341686)) (node (lf 66524279119913) (lf 139104127590605) (lf 963869287243235380) (lf 127553751547912))) (node (node (lf 1215988393071165446) (lf 12027736542807803314182) (lf 16712016057) (lf 94564442800158)) (node (lf 30239321546759) (lf 999917328870719638) (lf 3457327) (lf 900812290893873192)) (node (lf 7717969971) (lf 15906676933) (lf 3539325) (lf 1117004865827602496)) (node (lf 417835) (lf 1657386792527921232) (lf 1335360) (lf 11006148616))) (node (node (lf 14295408773) (lf 15570903238) (lf 14093884496544902398014) (lf 12080021534)) (node (lf 57727112241189) (lf 1728715) (lf 3547567) (lf 11543248940)) (node (lf 134702591025317) (lf 15503777959) (lf 98966985670686) (lf 7516979264)) (node (lf 8389107765) (lf 68727329169461) (lf 13690830883) (lf 8560027923010472411158)))) (node (node (node (lf 1409392645) (lf 17114325167) (lf 66528440279095) (lf 1144030862041055299)) (node (lf 156136825323532) (lf 62128917192777) (lf 3547567) (lf 954875276826345502)) (node (lf 11745452171) (lf 6376054815) (lf 3490145) (lf 1135002771931267118)) (node (lf 9076653869361651925142) (lf 68727060930667) (lf 94564442800163) (lf 16912449632))) (node (node (lf 1188989884648439812) (lf 46734412161093) (lf 140204310192311) (lf 92365419511838)) (node (lf 29140078370853) (lf 134704470204565) (lf 3359007) (lf 117655261069342)) (node (lf 11142328850567594852390) (lf 1892515) (lf 3375481) (lf 1116992771199598646)) (node (lf 136901614297269) (lf 62129856897071) (lf 1135006073083625524) (lf 12349038648))) (node (node (lf 7748434236364146507923) (lf 1035937878814244998) (lf 1007731) (lf 1144008871808172062)) (node (lf 100617059377319) (lf 778333) (lf 3359031) (lf 1116985074618466344)) (node (lf 16308936883) (lf 15369543845) (lf 3473791) (lf 786496)) (node (lf 1548459) (lf 16577880243) (lf 117653516058659) (lf 1044926379994693640))) (node (node (lf 30238650327059) (lf 13758980235) (lf 9408965512754617893054) (lf 100059853537310)) (node (lf 31338833158153) (lf 6510321741) (lf 3342663) (lf 1135001672419377196)) (node (lf 9002839869819446395028) (lf 57731139051561) (lf 1335326) (lf 139646433361984)) (node (lf 12685058221) (lf 139104664576181) (lf 14228414548) (lf 101166076067876)))) (node (node (node (lf 13221666949) (lf 175926223028284) (lf 69826975031351) (lf 1144031961552699459)) (node (lf 1288081174635470870) (lf 16309199059) (lf 3211535) (lf 1117004865827602462)) (node (lf 59926403964941) (lf 193520556818524) (lf 3260771) (lf 98963563216948)) (node (lf 1515577) (lf 62129722662989) (lf 95663954444323) (lf 116555749523540))) (node (node (lf 3020005387) (lf 125908377215173) (lf 1693419988264583272) (lf 1144006672784883742)) (node (lf 88255274414894044026257412) (lf 1098995421161226388) (lf 3522847) (lf 138546787516446)) (node (lf 1071961176664260774) (lf 7047258181) (lf 3506553) (lf 954863183003811894)) (node (lf 16711622837) (lf 140203773485231) (lf 954863187500105782) (lf 15570264168))) (node (node (lf 3556941829) (lf 40136939708425) (lf 2056435) (lf 95663954444318)) (node (lf 127005875364007) (lf 778315) (lf 3522875) (lf 810742497369554988)) (node (lf 29140480991253) (lf 7449927719) (lf 100066497421366) (lf 17046683712)) (node (lf 1400987) (lf 66528306159669) (lf 7516741696) (lf 13288128520))) (node (node (lf 10256777044238822162438) (lf 44535388872717) (lf 3162371) (lf 1144014369366392862)) (node (lf 10920724715757726105608) (lf 761941) (lf 3424597) (lf 94565516967980)) (node (lf 65424767508503) (lf 66527500509225) (lf 10939531294) (lf 1117002666804510792)) (node (lf 4362592311) (lf 136905641074869) (lf 1597536) (lf 8560118003799113007142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13288210502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4228309023) (lf 9150688575524852891828) (lf 17047249022)) (node (lf 14429905047) (lf 120960038027460) (lf 3260675) (lf 7516717086)) (node (lf 12416524453) (lf 16980353237) (lf 3359067) (lf 11677466670)) (node (lf 93696104730989123407855654) (lf 1117020816129425576) (lf 139651063988254) (lf 139651667968076))) (node (node (lf 2617368583) (lf 614467) (lf 140204444672183) (lf 1135043456478969976)) (node (lf 352291) (lf 1744981) (lf 3277079) (lf 16643981342)) (node (lf 15906218149) (lf 843843) (lf 3285391) (lf 1116991671688233012)) (node (lf 66524279136297) (lf 68726792429613) (lf 12080930868) (lf 138546787516512))) (node (node (lf 9887797121270128132100) (lf 8412670170696942895236) (lf 16712130745) (lf 918828887084204062)) (node (lf 8412526037914533249156) (lf 12617996332616565440534) (lf 3391789) (lf 918826688061112360)) (node (lf 1466419) (lf 16443580645) (lf 3391869) (lf 954875276826345536)) (node (lf 1007677) (lf 62129856913489) (lf 112155286831139) (lf 828744798566531080))) (node (node (lf 14295408787) (lf 12101532530700077006856) (lf 16980549869) (lf 819754091852234782)) (node (lf 1384489) (lf 1810635) (lf 3473729) (lf 819749697698054188)) (node (lf 93089501971846011145191444) (lf 16040911015) (lf 107213926793246) (lf 117655261069376)) (node (lf 8389140541) (lf 66528306044981) (lf 139646432993344) (lf 6789149498030877360148)))) (node (node (node (lf 7158066364012550996100) (lf 8523341855) (lf 66528440377399) (lf 1117009266760155220)) (node (lf 1269907) (lf 53331750395977) (lf 3449251) (lf 109958679560222)) (node (lf 90068884478223274941366282) (lf 8523620447) (lf 3408225) (lf 954858784957300782)) (node (lf 135802505322663) (lf 15906726091) (lf 810742494416699427) (lf 14362214486))) (node (node (lf 108862792450183) (lf 1663171) (lf 140204310421687) (lf 918826688060915742)) (node (lf 1400995) (lf 12544308438262509879316) (lf 3473693) (lf 116555749425182)) (node (lf 61026049810447) (lf 1925349) (lf 3195253) (lf 963870381587300406)) (node (lf 66524816023593) (lf 139104127393965) (lf 963869282075697204) (lf 747687708499165220))) (node (node (lf 1215997189164187654) (lf 12027736550504384708614) (lf 1121531563521933496) (lf 94565516541982)) (node (lf 30239724199943) (lf 1108007568553951382) (lf 3277107) (lf 11275075624)) (node (lf 92487031301390908245950482) (lf 15906676901) (lf 3359103) (lf 1144026463994478656)) (node (lf 11585104751533025017898) (lf 7986896947) (lf 548928) (lf 1044925280483049480))) (node (node (lf 14295670933) (lf 15570903236) (lf 14093884496544365527102) (lf 98962489376798)) (node (lf 31338833174537) (lf 1728667) (lf 3195205) (lf 963864884029161516)) (node (lf 6936804533563976614036) (lf 1908841) (lf 100066497314846) (lf 136347495694400)) (node (lf 499757) (lf 112434676557187077582389332) (lf 13691543628) (lf 6789149506826970382372)))) (node (node (node (lf 4630618117) (lf 1441187619047702584) (lf 66528440148023) (lf 117658683703382)) (node (lf 156136825651220) (lf 5839167571) (lf 3178761) (lf 963882476215304222)) (node (lf 15772016811) (lf 8523603999) (lf 3514795) (lf 819754094670823476)) (node (lf 9076626847213796245654) (lf 62129722712141) (lf 94568939651116) (lf 17046683744))) (node (node (lf 1006739467) (lf 97926681079912863791333380) (lf 9372063017957968363734) (lf 92366493253662)) (node (lf 55528357437477) (lf 1098999269653364932) (lf 3408159) (lf 7516979230)) (node (lf 11142328842320922066958) (lf 1990891) (lf 3408249) (lf 1135007169977516086)) (node (lf 12416639145) (lf 69826572574767) (lf 1144013269854871604) (lf 13154345028))) (node (node (lf 1220629) (lf 1035945575395639430) (lf 1007723) (lf 95661806960670)) (node (lf 100616656707719) (lf 761939) (lf 3424567) (lf 783720897457799212)) (node (lf 12282388627) (lf 7449944167) (lf 3506559) (lf 917568)) (node (lf 1564851) (lf 9224480056519836713138) (lf 117653516083264) (lf 12348489736))) (node (node (lf 47830836371475) (lf 15772246155) (lf 17114833145) (lf 12214255646)) (node (lf 57728185999397) (lf 8389402717) (lf 3457353) (lf 1144008871808335916)) (node (lf 9002857884217955877012) (lf 66528037642313) (lf 548894) (lf 1144050653250650176)) (node (lf 16980091061) (lf 134706483601589) (lf 786467) (lf 8560118002699601379364)))) (node (node (node (lf 13221798021) (lf 175926223028280) (lf 113039213253971786519593014) (lf 7516979235)) (node (lf 1288081174635470862) (lf 14295916691) (lf 3244303) (lf 14227767326)) (node (lf 59926403915789) (lf 1585320401457348688) (lf 3309923) (lf 1135006070465888308)) (node (lf 35737953558581) (lf 62129722662957) (lf 819754099167117364) (lf 1117009263874277460))) (node (node (lf 5167489035) (lf 117111478853765) (lf 1693419988264583224) (lf 783720896249823262)) (node (lf 99517145063557) (lf 1098999269653250196) (lf 3178789) (lf 139646433361950)) (node (lf 1433773) (lf 7852630117) (lf 3539321) (lf 1116992771199860790)) (node (lf 16711622825) (lf 140203773452463) (lf 954863182198366262) (lf 15838699628))) (node (node (lf 5704425477) (lf 44535120453641) (lf 2056427) (lf 95665028186142)) (node (lf 6715398561535624495238) (lf 1007711) (lf 3350935) (lf 819749694476828716)) (node (lf 64324987412517) (lf 7986798631) (lf 1335363) (lf 963886874261880896)) (node (lf 9224227824150015983770) (lf 68727329415253) (lf 136347495432227) (lf 655368))) (node (node (lf 12282159251) (lf 59928820162573) (lf 3187075) (lf 524318)) (node (lf 10920940896786378440740) (lf 8389369933) (lf 3539285) (lf 1116987273641721900)) (node (lf 30239992635415) (lf 108807456308923179341512744) (lf 13087014942) (lf 117661435084876)) (node (lf 4362592303) (lf 139104664461525) (lf 1335408) (lf 9002839861568947552294))))) (node (node (node (node (node (lf 1106053) (lf 15838576720) (lf 1106053) (lf 1106053)) (lf 8523341879) (lf 9298262528114529304756) (lf 963886879429279828)) (node (lf 1515671) (lf 129756131049668) (lf 3293443) (lf 136347495432222)) (node (lf 1400875) (lf 16980353229) (lf 3391835) (lf 95663954591790)) (node (lf 101717107859607) (lf 1049465172316979368) (lf 92363473551400) (lf 14227865684))) (node (node (lf 2617434119) (lf 680003) (lf 136905775440087) (lf 1144050653250650179)) (node (lf 417827) (lf 64327135043605) (lf 3375389) (lf 16912449566)) (node (lf 1062952877763674276) (lf 942147) (lf 3457393) (lf 918834384642506806)) (node (lf 35737953542185) (lf 68726792233005) (lf 954862087988478004) (lf 90170355646472))) (node (node (lf 25840603750411) (lf 56630687899719) (lf 16712114409) (lf 11543085086)) (node (lf 1368103) (lf 12618104422856248672278) (lf 3457325) (lf 11274813480)) (node (lf 3691421747) (lf 15638241477) (lf 3416479) (lf 112156629106752)) (node (lf 516139) (lf 1657386792662171752) (lf 112163272884288) (lf 747687700647411720))) (node (node (lf 117110136283283) (lf 128106595147973) (lf 9335178535360133824700) (lf 98960341893150)) (node (lf 31338833174565) (lf 1827027) (lf 3506497) (lf 9297978762848117375020)) (node (lf 93091568025198314593337380) (lf 16577781959) (lf 95668450738206) (lf 1117010363385823296)) (node (lf 4094074925) (lf 66528305913909) (lf 13423108168) (lf 134150351650836)))) (node (node (node (lf 1409359877) (lf 12819292335) (lf 69827109511255) (lf 1117009263874179139)) (node (lf 1269899) (lf 62127843418185) (lf 3482023) (lf 1117002666804314142)) (node (lf 11611234443) (lf 6510338079) (lf 3440993) (lf 95665028595758)) (node (lf 7010591510958326464662) (lf 9224444023324234301610) (lf 94562295316515) (lf 917600))) (node (node (lf 40134925950983) (lf 1728707) (lf 140204310323415) (lf 11274616862)) (node (lf 1466531) (lf 134704470319301) (lf 3490077) (lf 1117009263874179102)) (node (lf 61026049777679) (lf 1876131) (lf 3211639) (lf 100062001102902)) (node (lf 101717107974313) (lf 1957999) (lf 98966986031156) (lf 1044925283906158628))) (node (node (lf 1543675923) (lf 127008023060679) (lf 1024123) (lf 1116987273641295902)) (node (lf 56628540203047) (lf 1108003719927611542) (lf 3391797) (lf 954855486422417448)) (node (lf 12282405043) (lf 16443547845) (lf 3383707) (lf 14227767360)) (node (lf 1564861) (lf 111830139851395719213236274) (lf 1597504) (lf 828753594659684360))) (node (node (lf 954862087049461892) (lf 7181279307) (lf 17114783983) (lf 98963563118622)) (node (lf 57728185999399) (lf 9224371956932425629850) (lf 3293509) (lf 94565516705836)) (node (lf 9002857885867424759972) (lf 66528037642343) (lf 109964249595934) (lf 138546787385408)) (node (lf 8389107757) (lf 112434676557187077582389300) (lf 112163273048140) (lf 91270471270436)))) (node (node (node (lf 2483200005) (lf 1441187619047702584) (lf 69826975260759) (lf 1117010363385823299)) (node (lf 156136825651212) (lf 7718215763) (lf 3211529) (lf 112156629106718)) (node (lf 1417261) (lf 17114587351) (lf 3539297) (lf 12080119860)) (node (lf 9076653869361651826838) (lf 62129722712109) (lf 1135001672419213347) (lf 16643981424))) (node (node (lf 2885787659) (lf 97926681115943859833552900) (lf 9150697582724241866934) (lf 1116985074618007582)) (node (lf 55528894308389) (lf 990909030104334484) (lf 3440927) (lf 138546787385374)) (node (lf 11142328850567594852366) (lf 1990819) (lf 3424633) (lf 1144014369366474806)) (node (lf 16711622839) (lf 69826438324271) (lf 100059853537315) (lf 13288562758))) (node (node (lf 3556941843) (lf 1646665) (lf 2072827) (lf 11677319198)) (node (lf 127005875314855) (lf 1007709) (lf 3359035) (lf 783720899605282860)) (node (lf 16308953267) (lf 7986815079) (lf 3539327) (lf 16643981376)) (node (lf 1564843) (lf 2007157) (lf 13087014976) (lf 1044936275599491080))) (node (node (lf 30238650327047) (lf 1679437) (lf 2081016) (lf 100063074762782)) (node (lf 57727112224777) (lf 794717) (lf 3391821) (lf 112161729380396)) (node (lf 9002857885867424645268) (lf 66528037642281) (lf 116559171977246) (lf 1144052852273938496)) (node (lf 16980091053) (lf 139104933028053) (lf 1335392) (lf 135250937036836)))) (node (node (node (lf 107763146588293) (lf 175926223011896) (lf 136905775538391) (lf 136350381572192)) (node (lf 1335331) (lf 16309215443) (lf 3178773) (lf 14362001438)) (node (lf 11068532865973856059428) (lf 193520556818512) (lf 3342691) (lf 12080382004)) (node (lf 66524279136309) (lf 68727060930637) (lf 98960341893155) (lf 1144030862041153620))) (node (node (lf 3020005381) (lf 125908377247941) (lf 1693419988264484920) (lf 810742494416699422)) (node (lf 99517413499013) (lf 1761367) (lf 3457321) (lf 774711501327269928)) (node (lf 1433769) (lf 7315693637) (lf 3187075) (lf 1144014369366736950)) (node (lf 1116994424628740264) (lf 131407344877742) (lf 963870381587324982) (lf 15972917358))) (node (node (lf 5704687637) (lf 44535120437257) (lf 2072701) (lf 1116988373152940062)) (node (lf 8486322024707362447522) (lf 12765696389844770111562) (lf 3375425) (lf 7527091331768779194412)) (node (lf 64324987412501) (lf 16577798375) (lf 116559171977283) (lf 116554675683392)) (node (lf 4362575925) (lf 68727329415221) (lf 136347495456832) (lf 13153894412))) (node (node (lf 14429642899) (lf 59928551661581) (lf 3195139) (lf 116553870213150)) (node (lf 10920940896786378440712) (lf 761933) (lf 3359063) (lf 810743596881182766)) (node (lf 65424633258007) (lf 136904835915977) (lf 136350381572126) (lf 13690994764)) (node (lf 4362592287) (lf 139104664461493) (lf 16912769148) (lf 108864805060676))))))
set_option maxRecDepth 524288 in
private def p14003 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x68406487f89073082c41c481d8616207242cc21110b1003e0078872871711541c543cf88a60f3a0a6c0a7029911f6052847c821b0294086487d83da21aa3d6c31510f90c46103831085f307c43d641eb85f207aa145c01d0515220e1798291063921ae17f886a91030bfc10c882110d521fe249883a90fb0834235454783e20c0440f880d012a151c27c435381a614e2188c31106a521ee0f0821490870c3418d483386160d3a240c481013513d601a801309e9209e18d884308d51ec61fd88268f5f079429847ad8602025a3d5c23904d91ea641984628f4f1ea43d387aa8f531ea43d880e90f5d1ea607880f70f591e9e3d480eb0f4d03161a880c490f30c5404e436b860207c4231402b80560daa43bc11f098e1392417c301105d155e2a6855689eb13d4030438786860e1a43ac085011500c624b803090e700840184871837205b2437c30f10c121b60ff821890d7010c04b48698372022a433c1fb0306086426ac4d509c5219614c82b690c70fcc1ff8338880b0c3419a884306350cc6198832b08090cd6103833490c3027442fc4b3063521662198858887b06a421e40df86d2037a42ec2f509b9216e1da885690b302140c94857841a0c54236454780aa151a42ac2fd08c50cd6186833490a7042409042c780e20b1a428c0d90a71213e22d848890270c4440941eb83d60fac230484d8632136429d4839876a11b241bc40900e20652417c217105b2054231482780da0ae240cc4af08d913f614e8052896312c427e453d892614f2409c40f08d5153e1bb83ca887b0f9c21e454787ae05c229fc0c9030914c617c83e108c114ae1f084f886a7106c2354335882211aa122c0710812064a0b5c3530489041619a832d08090316082816b0189091600e8244832f006c0cb452980da05c21c7c271071d14960a7819286d70dac07044ed88f60df624c8044846b08d4276837c8a47053c10781928a3f01b4407451d80fe014a28dc35301890a2e1a980c2850f0a1c172828a8a2b0c6c242850c8a27053c0b6450986d20382283c1150671127610881dc80cf019c029404d809a127424142b3856e0bac14241978566065a282c273007113de107882c84870d2c12144f5894600121a7c2f70635076e22e81da817708a41a740a1814202ea11bc221046d11ae228846a89d7113c40c44dd889e20ba230c44f08c10936111824c88c7113c231446d88a211b225dc4eb097512c627584b089b31454289408d89ba023222dc50908b5134e29484f4897f14a425f43cf8a8e0f3a242c547090907362a381cc899b151c27b438b8a9e0e2a16fc54f05bd130e2a784d2829b14940a6410d8a62043223dc53f08f50f3e29583ce8717148c1c543298a3e0ca2244c51d0651121e28d832885bf141416f44858a0e0b7a0e6c4d903990536266814c821b130c0864005890a0012241c483000911ee23d800488b7121c002408d89120012029c08d00a50f5622d83d481c302ac07040df8156037a062c0a90189030e05480c281bb02ac06e438f88ba0e3a151c22f0545119e22b846689f307c440942438452090a071c02b01c5135e1148838886b0c1c413436385320b22129c36304a50a261398288831302ac0c4836901bd0f46154850d068f151c27c42e39042085212ac02b04a90b462a784d7039906361b0818c857b0f4421a42498446092215dc4290329099e15d82e3057909161148244831b0d1c133418b831606340ee426784ce0e0a167c2cf05ce0b42408c02b106d129614c82cc869f0f441a78338832f08a44084195832a07540cb449d8a6212720bbc525094905ce0bb81d102e512e625c809a8a8307fc1878844898f14a42634539841e063a26dc1cd09d6136a26ac53909a914b62a0852c8a8b02b4087800c8497088c1254537829e077227dc53909f5122e2a2848b0a1a0c6a246c48d0a6d08d61108234908b211418d484b860608e4142483b83fa20ea424c3fd07e20ce2423c31d108b086c280c5130a2a139a25bc457060a0fdc2334481858e140425b447f800a120423f4843895e142a420c21308e520fe1a28384907b053c0c8483b83ca086a239c45908e512862a084a090730d4c00e824289df14242774039811e00e2129c22b04a520de1158838896720dc259483986d6094a41bc54f0a1501ae032806b001920d618182b69067148418e425584560dac12a40e381560dac071433f86760cfa251c525094520c628584ff8a9e13fa262c54709891486406850c8a03123428044d189a214e4255433f867e0f2a254c48b09520252276c4ed0a821482417c3e303d61182293c21d0a91123e2478526903307b440c482383d2208a416c1991057076409d4829815a02bc0ee482788ae07dc1d68466904b0ddc1e44813889e204a411c44f06020f8c230482189c2207e2a384a88983205410b447d88fa130408644cf8a8e133a40ec295058d206e02a83d70571206618083a108c5205e1808094902b2034270481386021182408c34f0489155e26f821689d3155c10b8493892613a228cc47d0a320ca2265c529099513262a784c8901f0a6415c480d8a8e1512405c4df0a9b153c25944b98aaa145425c44af8a9e1532248c21b0a9a153c26f421f861e1a9210ec491095d070610f81c10439202617b81e301290c8618781ff01350c7e19082d3063d076e1c781db05dd) (q (ReplayFast.packedGroup 6 0xfec4434259845608a412d87d90fb609643ee425b845608a412e822b0452200412d880481bf17a406f87dd0456097c12c87da84bf08a43ec40df8bd208ac114857d01be143418f825d84be09743ff40df83e208a440680df06d60e4414385710b8e175e18789150de115f60f882290afa175c37884e1101a0dac1c880df050e17ba06fc22901be1e8c40047fb83621fea48cc0a5014e07323d1c81f101a0be413f836a8bd31dec2f44781840208623bdc229045609a23bcc3010635037e0f8881f101a037c17c46cb880214a21bdc1ef07420bd4231428d851a0a4c3c0437986f61b4c3d183790ef50dee1bd86d106ea1b2a1bdc37706f61de2417c1f1105d245e0ff830f108d2456273891389b20d3a1a0c1a31191005e00b83410141227e44f88089223207c24142eb85d60b9415a490f86060ad2486c377034a1102294c14f036214a2416c1e5074220b444b490b87f223ea478c8f109cd24260d488f289d3077c0d484e8871f0ea41c7490787560ff42334813841a204a482c1df11c1240e0f48094911f082c3e641918366064205fc1e3017d1ea608a888e8e030bd43d44067847a019c0064207840e1c02480c1e3120120661868819063522760f68096853b01b41fd889d115d02fe0f6829c803f02fc00f48af837622ba480c2e3012d0a8603182a0904f0c3c106882691ff078c42348fd83da025247dc1f508cd206640c850a91f30c34100884691e70c7c442c50103810a760f886f280cf0a74033485f82d60a1a00ec01d050d14760f1809685430a8428e47fb810a22ea3fac41108361d9a00ec01d11091f5e0fa886308cd1f3618688268f93078c436474b80e203da0a8c14f0422063a033c15100cd14760a8851c8de307fc10d4679868e0aa2314c74b10fa1bc224ec81f10f903e647986790c6e068c314401f80d2007a07bc30f10be026a07ac459029e1272077c30b063503ae3e680ef0f9203ac07b80f481df1f3407c80ef01e91f263e480f10fd91f363e687d701ce03cc07a47d78ff603a43eb47cd8fea1fc407687cc910b07cc00d888491ef07640e9817491eb20540e04889861e0c723d7c1e5111222e2260c7af03ca1302259c31d0966027233cc1ad034219e22abc557013923ce3158687034a19ca320c6410346193a29fc2030a7d218618781ff10c123c626c831e8f9f0c2c161409984120262147c28f0f9d23be43e88ed9042225a274c20109d2204a256c043074612b20c1c109026502662a684c305a20264095818281b3020406c81948edb069c0d5876c839703240d281cb0a7d13460a384d091d7067439c48e983ca118a473c10903ce073246bc80d10a9057626281cd02ba047a26ac14703f6232426a81849017202c46441dd83ee077240bc8d7102d13460f484d0912b02c444a44d189a223521b7c3b306de0f2245bc42309491cf621984a48e2b1cf438c88b70e291cf647388b70e79239e3b6819f0e5d23960a3816690cf051c0ce886691bf078c10d4527902e13e402a88de83d7235429381ea819f207c067479b91aa1e6a471c16109c1134602f84d091c306a410c48b7833a068c392473d83521cf2435c1a90f21214e18987a087cb084445b43db87b60f9419444ad90a612b443548df87ae203a067c4e1019d05860f8816091bb07f443d413980ae016c04641358272071c09a48db8852021415d802b059d10de21b82eb109523661c4810c91af058c27c48d583d20bec02f80949117081444547e582c61f9228dc01d0a35058640f880d102e058427c48d383ca1f4e3e9821489a313440b448d187f20c1c1a648a983c2047a449c3bb11250d360fa834d08cd00660b8801902dd02f605e88a8919f0c54106809a919b07d4200830508cd21e610688789197093c13548c983f6085241ac299086f08e441a435186d210da061c16d06a2030a463c299060608e415a48c5840e0c543d6817f0135225e0f0821a848b0c54106854d095e09121a8c16d06a205c21a6c16f069a225a090c4ad0241033e100821a819b033c066884e918710940c947d3902a13e2141c30305051f3e1ba83ca8f8f10cc29240f58f9e1f1c07a87d29183032436648bf882a0a54240c313090122f60408850890707c440b410d821a120a25cc20d062a12e442b48bb829e063a188c313041a0c4403c84b88323053c212819081bf0bf413e84628053037c07180dd00520b3a45cc1e508c122de2198472916b11a423b44a989521382459c2d3012922c617d8094915f0fec0368172915b0dd4220413182620b7404e42c788120b1a455c465024d22060f18880915301a40b6445d8106094416742458f5a091404d411188ba04440ee41318a9a132409882d0914f01e418988a5842a228e405809a898f0c040f880950a4e13e2256c4c7095922860d187388d87228436186d2914306b40d0873c81c300a407046c383461b0a44fc821043522761458266913707f40ff865a8a8f053c2a3489982a60f5244bc16f02e20064061488d88c62226446854a82fb0c0c11c8889056904c6098817d01310e9e0f782fd074e118c2a4821d10d522461eb8174905310c444845079052141c0ee4895820e049a442c88502e9072e0e5813291270ef419c4891885a0ce2447c3bb071d2236249821a911701e4189809a91130bac1414855873e2152443c06d04cd22160ec812690e7) (ReplayFast.packedGroup 6 0x2ac054858908f206ec0c880eb0ada111c0b940ad813e02bc23a80ac815f02bc054813f09ba078c26a85f7113e046c02a81f510e1046e44f85f300be1692056c333065e02ac05680af015216241c287a701d6021c19b81430236077219bc45906660cbc05580ad066e02bc109848b027607d42378199037d13760a0813f03c613542fb8527113e01542b985ed0ffe1f5c21b85e686430bdc17d860a813f172c30181e30bee0c34100809f0436137c270855d0ae61534257881f05ee227c19088791072137404b4173903a05ca2a1c1fb1059149e179852703c613542a18291122e23bc2b1454391de1652293c5270bb1086610c857a8a4f1644256859889bb013c009804c804f06dc01385810c32222c2e1411b8236050a26ac1fd03fe159a17ec2fd0ac9112e257854d062a026c41b87ac888b0c1c2334421809e008c23d404d804600d402644078842055c0c943eb835209721c4c31707110d5e0ef835687d308143ef4389810a1cf21aec3050c09079e0fa86ca82c70c1c483401782c6005a0aec1e702b9033605180cc8397080c0e54357833a135219ec12510bd0b860ef8866817b06e405e42bb862e210408a842e84bb1f6418d41dd88ae077210ec2ff120108662e0888b0c2906f60f1889e8303119c22384768237073c05680a9024e172c2b9839103f217f42fb811b0bfe04ae17a856482370eb403785ec821b06dc46d40f183c60bfc04a406f85221ffa013c2f703c615b4227819b043224043e9882f09be13841f483df103e2034404881700b6015c0af82d1006e0e240de8087088a066c225856d015602a401387a30fd21fac3e180f10ac1009e05580a90fde02a43fb8027013e0d740c0855b109d002e00482a50b5e16cc005806f021a142c286854d103e203440487e100aa0f5c08d85ab0616156404f856b03fe0274190802300ea08d2086c06f015606dc15d810c82370a6440784290ad60b8412e82cc80df0bdc0f1859d03f6086c2b284e109ce207c40684d905f201bc086c8330b5501be17b85270606168c2b5827d1111002e2d78009054a16cc00580cb0afd00860f185408017156404f84c70fc2150c2a6856b03fe0c3c04e83210046013c10e400980420fac00485af0b66169c3f0854909b20cec187856a80130084005800900de04343128620821b0fac1978337080e16c4086861109ba15da086c05f0fcd00861978337080e078c055881b004218442d988d5103e138428688330c32183410c819b033a0aec2e1402180421692065c1e30bad0086005800900de07ac0558021019605840ce850d0b760aec4198606819707ac0f180cb021a21b42bb410d83d6113c0f184df09c2207c406880905f21f841b5805b00ae057c2a6855f013e15dc0ff830f0f4602741688027025600d408d88d8819702ac05487ed0fca1ff2010c1eb0abe113c17b81e30156027c054819b089606f40db858b0b7607ec4648147105e1f4c48084df09c21394168833d07be207c40684bf023600dc1c48809102e004c02b80cb09aa219c07d87f100420d5c42740cb8192032c086481b8c4216bc312c1eb0c1518360ff85808b6318942d881eb0c19201e2ff85458602078c10d85450f5d200e4518886900323d42754585835e16122a2c3d709c215140b947e383fe01c43d1c30f1149137617a81e503521e8c26e47e185ea22e23efc079117d15b60ff81fb0ad91f5e14985f68e0307bc1d082930e0115fe2bf83e30ad51dee23683c306390fae1f586250b660f9c30843eb87d6169c1f085b087d70f8c1f5860c8de306740e042bb810a0aea302c3f7101d17ee18b88b68b9f0c3c18a879489a30674268451f8802147a2c2c0d31079135e12d84d7115d15e60a781b102e10e3e0fe88ee822b04541c7456f86160cea217c42f085609e22b4c2f7108515960f2888c8953078c25485708a8b015448844f580e215341904461903e2034241881b08c10ab617d805f05590d560f286f086770bc418d421d8a8615242a6821d013a08d624184f505f1037e19d8355078209fc11a406781be019a284c0df0fad141e06f88928917037c283433981be20a2035c0df00d50b2e06f8862850b037c2a2427b81be212213cc0df0671003606f800c845b0bd4186848a81bb14240c980dc8457239c270416d83b2074c0b64229845208ac3f082790fbd08ae13e827f100108a640387e304f6200a06fc229045a0b2c115850d103e037c2b48565060e0a122b4c2cb0ade173c0fe813d0ad108ae11582cb0af220cc2fd456f8596173c2fd822b0af20c2c48d42cb8bf60c3c2e7825983fe246a117c4e709b220ca115c585062e08ac1178259059601c4302891f0ef615ba48fc5fb0b9e07fc07b45238362148a48ec1ad0381181617b85fa8b0b173c30282010bf6161448dc2f711bf078c42248d783c60bdc1008844903b015444f478188122072280c2f7108614042b8c1e30f0115962b8887d0ac9122e2458462918707fc44b44ad83da12b22c2c30d061e1612443c1ff11bd202e0ce81df1016222a3ffc2f70ffd201646b84e08fff078c48b45c7836e171a3ecc5010431127624e850c8b0707f410d44b18346070206fc0df0b050ab646a84b105591e8e40a886c8a7b14f422045ef87f217a60fa81708b8f053c10888c28afb082c40c425f834e07020c8c21103210976038832084b7))) (q (ReplayFast.packedGroup 6 0x7f40ff865e893b07f40ff865c89230bdc0f1825c891321f437544878eaa0a443a1447f90fa1bd223dc39f11d1117e020804f009904ae1cf812a88b7128c00243e5861e19f21afc8f104350ade0fe889683130ed43aa4187817e025a086c10d005100ae0158189030e0b3a142c377087509461da857c847f0c0c11f82b684870e14127835f059d014e0ec80530509043e18b83e481e7043c01c40ed8486065c233402d84a200b2073c0e708b603cc07687ee81cf039c3fc445b81ce1f42213c9130aa905ee21d817b08811086182851e86cf0d9c1af826a883b08040fd867a85b30b6419d43ef86c20b3a1f6c307015d0f861f087ae87b7015441a43d5815a0022166c67f11aa199a164c8d50e2d094e16682c90106094a1e9c30f09650f3e1878690871b0e34005438187f210d2103c2010416081a1bfc37f070200321e0c23f121d0e361428504853f0a7c1ea4371810a148a14bc083052d0bce17882f30d250d4614c83030f610a5e03f800a82ef0164046832707b20a5c20683ce80f701ec0bb8004869f0dc41cd83ca86931da43fa872c8317062c1e98350830b07a404b40cd819a06121a3c2c506510d06187869e80030004210404d8002013211ac00104690cce00083da8273000409c40cd80020332002c00100090236000808c865f000423d432980021222193c00106510c96000848685bf000428c42c58002116a155c00108fd0aa61ba843e84f713ac40a887a844f0b74168889502cd08961008491107105ce0b9883a82df14c4290833a818303040b742238046011c110c81f101a00040f883010906025c42a804f002613b20e7c20d08a2153425788c505a1072624e8882838b075c122418d839e0912000c5750bf20c3c17b818d000218020c6c44f04f614341a74001844e00042fc82f706920714187831b0a1a207c04a805506ba08940c686270a2e124c0e48299060a0ae420085b511c217920c6c227000217e417b8349038a0c3c18d850d103e025402a835d039203dc0388299060a088411183170f6e1ed415c84a5031a119423787bb0f7a1efc04583c103360b7c2ed42278bf20bdc1548227038a0d22154c5f905ee07241a442278bf20bdc187831b0a1a207c04a80550a2e124c07b807100020b1423a82a9044e174416f834111c2066c2de85a904221f1a113c5f9061e01c417b831b0a1a207c04a8055058a11d41a4822104460aac11382df0bb616843d981b90f6e1ed42c3818d06ee1eea113c5f9061e0bdc18d850d0336207c1138094864701c404542a98bf20bdc15442c58bf20bdc11285e505be066c045422780e20bf2001c3f90955000619782250666000415285f905ee0d240e2830f0636072428584ff065e117c1128327044e0c941918223058a1f3c20e852f0a5a0fb400182a9908a177a001c3f70f8100062fc82f706920714187831b0a1a207c04a83470a1613fc197845f044a0c9c113832504460e3416287cf083a14bc250852d0002235430984750c1d00062fc82f7064e08840018001044e0c8c03083ef05510e3611283338c3611d430b432f8bf20c3c17b8221044e0e341a4831b038a143428b881f068e124c04a805506660cbc21385d50c120b7c1a082a9033616fc1eb8282865f17e417b8349038a0c3c18d850d103e025402a81c901ee01c428b8493068e142c27f822704460b143e78409065e17442de82df11c208440cd85250b510cbe2fc82f70442089c19784bb055216e42d083d7095707d42bc43338bf208942f283330c350e362fc830f05ee12ac2ea838d05bd12ae2fc830f05ee0b141a481c9038a12ac42285b8895717e418782f7069207240e280ef0a2e124c0f384ab11c21732255c1c5039217e417b88450b4108962fc82f7044e0894228830d0a29109e30485ad055717e446a805f095613ec155441f884e107c00644c780aa0d7225dc227055912d627b81990917055c056448586ee02cc07e448183c6229a223c29f113110e601388c6885f12d444542ab8442089c17882aa871b068c0d485bf03ce16b21a4c227044a0c3c28a43398a1a1de2199c613065f0c2c110822705e20cec19782df0a1a10e433c42df844e089418d83330a16071416f433787ae10d2199c227044a09740e48514865f089c11187cf106215ba120c06b0016090415b42ad87ce0ab2175c14f0362216213cc23904f20f5c175884a86430e7c2b242fd80aa022a165c39f06d50b16113822300f20b1428184bb11150aee20a820500f2120209dc21303a2074c0cc846f02750ace05888908507053c2f4427b844a089c24242798606131c02a82b284330c0c1fb82eb056a0a0c14d83a9001907760fe884681d3078447c40e781ce1f5407487f281cf039c07687ca83230754415417389ce136426f84af04020c3417a877b0255046e1cf82fc81d70d241c6800c8013002415d40bb801210ba033c00900cd02be0048508815b002428340ab80120ce2035c00900d502a600482ca813f002405d4027801209ea006c00904f1002e00680098bfa172c056809f0152078c00484dd0b1211e4457800b034e070426f84e10a9a207c01385f7101201542b987e30115009e05488af001606dc04385fb004e0862004c0ad0152002419080ab0af6182c31081ff0f5e15141f081bb0c3d02ae04f80ad001202a4055813f0372135440340ab83c6) (q (ReplayFast.packedGroup 6 0x84406c80c31176001c06e40d983ea084427781af0202144a013c0fb08ea009c09f80d8804f040c0ff81e3042a228c0ff80fb03c6085427284bf09c2207c013871f00e200140a1813f08ea1b4c46a80b30f3a04bc09d414380e2050c1bb80b3027703f4063813a828704fc36640278e3e01c40ff81e3042a138c24684e5097e138440f800501f6050c013878a828704fc23a82110da62354059879d02c604bc07e80c7096a02ae23781150155009e038813f0422142401386cd06ee02cc22080fd07ae031c22284f703320eac245412f86da1eac1bc4027860e10c423780cf022a119c1eb802708820ddc36740fb81f611d4435871e8237026c081c3130f1503ee0ff81e3042a137c2a6806b0f160c4c04d832301e306d40a1409f808e1c2a035c06b03c601540ff809f01ae11d403680f105f623b404a40f18f3a1cec240879881af23ac38f409f83fe0854044c4df0a9a1e2c445873880d707fc44b80d7013e07d409f847501b2035c0f18055000a027c0fa84e1103e137c2a681ff1166026c0e9847500e2139425f81d1011204fc02a81e30a722144063806b01f603c446a879c81e3235424286ce81af027c0fa81d303a200140ff871f112e07fc3c5831309be153404d807109c612341088089031e064c20484250f2210f43c3806b01aa050a035c50500d5027e0ff8897000a01540ff81e309be13842a6881f1166026c038809f04220c1c0368063036222ec2928369085a11bc06782a3015e11c413881da813f001423a80d7027e027c06cc1d50a061c9204fc4df0a9a07fc0f1805509c2207c459809b00e204fc0448475099e084404f819301b205140ec850500d603c407dc8b10e4103c60b4816501661b4c1f386ce813f0c1c218846f019e0454233809f050d035e0ff84df0a9a078c02a84e1103e22cc04d8071011211d4267871f0f2206a41088055000a03c40c98195028a055c0b483d7088a0ea41d5800d01ae050a078c21100aa0c1c067846707ae05a40a2818f04aa050c081828704d6065a067c3a9075602aa066c5cf03c208943ca40b787560fb2050c2a712190016002877e80ef04e419383330292059a00bc1a303fe08ac0a380570272114c0668413064d00163a98017040202dc00286b702361ad2002c017016e001409e80a105fe080403b4005802e0c5405b826f0282033c30e8004819f080417f81e3044a087205bc753002e0c8405b80cf040223bc09e86fa819f1a84094813d0086078c10086bf0b26086c1ab84e1035a069c0d0881f0dfa1b6c37184dd01e102de1c5861d0d6a001638780050da100f60f182e2800b078c18a820108a2086c06784df09c213941e380f10a9a12bc25f803d0082233c04e88570f5a013c011800107720edc096812f058a001424a81cd039e0f34194814d016e069c07e80fb06e600ca1c5c6a104020c540f1821b044a137c270859b0a9a207c467809d078e117c0784321827e0c821abc31503c60bfc10085711202037c25484df0082013c2a68347809a0272190c017028209ba0e2c1d9038909be1378321071e1bea190c1e3044a0c54256864a84df0e3c36b40c1829e07dc21880ab015203020eac76d03521b4a070c211107a1494070847280630aac018406980c601a400541318a9a04c200bc753002e1e3c35081ff03a90876190871283ab0bfc190879281431bec1d387a480ef1e4c41686f8802f1d4c3ca878f0d4211d41a3813d068e005c137831703fe07dc38587910e7212c40d184df09c21394271821d0216207c25f848f091a010401e80f100aa01dc38f81410d9a0ddc06480a1087e03f41d78409016211cc0ea81d7115605d203bc5f500ee0d5a137c7910f16120439c4017868e005c1c482eb04de09f200bc1ff03c61c2c3c885f50f160c4c10d84df09c21394271854d103e12fc247848d013a026c1e380f1008e010400084bd002e06b41abc1410d99005e08b81410d9a0ddc0508441025e005c07e43478f1e010c37c42e18352155a101c301105901de37884e5097e06741bb80c9040603f2008c01100ed09f6388865b0e1a1bfc0d488d510421f22137c10f075e0bac1c481e303fa086c27084e5103e123c1e380f109b6050405086c111aa1b3a050c37704f901de039807705560cbc24b84bd006602841cd828e8407015c1708357016e01dc2068413068d003e03b8203001d042e13783b1072a042c1c5448183461202284c2950559141e3cd87228a0706b436044db8e4a017c3ce40a788b60182052c0a5014e0b421c7c38f0e0e010c387438f895a0e3c3b544c1829a001210bc1ad042d11860f88460883306b426042e391aa069c171422b83fa06740a3822b11b90f1e17f851c84fb0f1c13e882486c30ddc29e426984da0d841344235809e08d21f1c3e30352234a192c4510416223c26d841708320c9227dc1b30a8d13be0d788ba82db222c36e4123824605b225dc2910f19044e08984ba89db194c15b8662864b053419244dd80aa000a24dc2ab093513563fa840f0e650e8e3c1882d0ded010e1d181e111de071c02144bb841e14da101c32f0929060e14886a28243080c0648182808721f40218120896707bc0b744ab89de0ca21b2c30d0d5103861b280e081db21f4329401b803603b2240c205090100ae0158028883b07fc20e44a3841e161206fc1ff1149005600a80de8943) (ReplayFast.packedGroup 6 0x21bc02380f7004601c4175872900e601ec02a805d0002023424a84f3001e0a4c01982490fb6022c07181b90fa20324363400f8b9201cc04684f3016a0dbc3a0824d06ea098c13080a1001d01ee04a81ed0dd610d40a083d7121a1b1a00bc69f0176005c33e807b0d4502a6348812b0d4d01ee03d81fd05ee078c35386a504361ebc1f084e707ae1a7426c88c7019e0c7a00bc0bb0cfa1a8c00b807b83fa078c348821b052223c200bc017086a01ec0a083d7015e03e40e084e3091a1a94317890d0ce9005e351842103ea036417580d5002e139c357821f015103660fe80d786ca246a00bc1fd01aa137c27084e309ce132440f84c5091a136418f869d0c8e19d4178833b03c606f428e810903460b7402a801300b200ec1688017028a0f0c1e288a90566110206ac2b70c820702068c6a3019f0a4c34540cd818e207c19c40c7804608d404a40c38026029a018c1ed113a00ec04a8013006102ee05d8656817b0c3c48d40bb861e096438240b584ae00cc3ee40a989b20cea051c1b3084a038204fc4d5069101461058451021207b417b88331032223c116850b0a1a145c1db841b074a0b4440f8919064a014404a407b860e0eb403d4017826604dc05180168113103c3e6408583c6160a025c1e3045e160a01ec303048100160028752806f07fc41d84df09c2153404e8223013500960ff8202800b1c7c01e8005028204fc0ef889b043613840b0889b0f1e09ec37c4005804a04f444d8025000a077c10d84e1101a207c26f84c9022e113c13b89190f1e0dac27c82f909060e4c1cc83df0026015c0af82d1006e011424c832f05be11f406883b3026a012435040258096077c0e381ff0c9618cc35a802504be0e8443b404b83be1e3c02588010df1012e471821a807b001c3c940258112192a00bc0250936012a003c0b501760014054800703ee0eb425b8381010a001c21a83d703ee0eb409e8287007a146c18a81270f1e1ce400b8107013d02160548007086a110c22481f7075a12dc1c0800703ee0eb409e8469050e146c09381d903ae064c038803d0972071404284a70a0d00f634186330cda1aac100803c81530504003409f840e027c23685510aa6207c26580bd026602a437f40bd8ebe235438c40bb916a02d605a8752817300041be40b5816a11d43ca40b5816a1e42057c10f05d60e2405740b5800a001c21a83d702821e3c366891d035a0d82057c331020a0efa055c1c508960354282800a81531c0c268870c80cb055403284fc810b027c3ca401791821c2a004c299010a0c5c00483d508560fc400b409f876a1c2a003c7530f1e001c37c40998802231a044c0b30c6501ee485847680d70c1c0d8814f00d623ec1a680cf094501ae10983ff00d5009e10884c909fe04cc0638151058e20f2003c6a1000e173c0ff8027112e138440f84df095e153404c807b0252078c04e809b013e11442358919081210841b887870e720bec03980950112025a04fc1ff000e009c44b84df0a9a027404d84e1103e026403d812903c6188c210879f05f6025404b804f011301740264027800e173c04c807b03fe00140f1809f112e137c270854d095e207c04d846d08d601c41d784090e3e009c16780a90e72051c0ce84110112131c3c840a9822a13dc06d84391021027e0038794813301ec00381ff000a0c1c04f8099112e137c2a684af013601c4054846b0812148c3c583110e7102a63d0888b0e7e083c0d8814f0a4604fc45d834d01b60fe415e409f862a214a04cc07b000e001438f81ff060e1e5444b878b09be138440584e90a9a12bc40f87390f22026c236846b004e083c09f81b707ee01c41d78409048a112c2038115089a074406d818106fe0e1a03dc007019a1c2a00bc8c704a5001e0038005002e01ec048c09107520eac1ea80bb07e6111a048c30711f61ea41f683ff077a002203dc1e300f611d40ff8715042a137c270854d103e009c18b82990132015404a82d3013601c4048409985320c1c15c823f07e20f52048c4a508560f54042c3fd078101ee183810f08660eec1de807b029e02a4057829f07560f5203dc1ff112e138440f8389004d00c602c807a804f1c7c46a8786802f001c00281e3010a11d40ff8017112e137c39c80270e15005e00b8791114207fc44b84e109c6123427284bf09be1ce438584210f0e0bec40f809500b2017402a84c90a9a027c2fa8049011a024404d82dd013205140a580310d9a0ddc09080c907620ecc07e80b5064d00c60fa830701ca06e405e803102e21f142328289052d024617d881f012a017426485f501221b341bb8121019210fc1d883b301fa05fc05a8176812301c402a8868802f07fc06b821509be153400b809d05ba1c7c39c822b0e15005e0ff80d7042a1384267881f09be130c18387910bea1c7c04f88d50e721e1c0a382990112015402d82b907ae239438580b9009208ac22a80168113133c40f8095012205940b482d7023a04640ae4085800e11d417581ff112e137c264810f075e10cc1c4808504fa042409980c701e20652035c3f3015602b441e811501b602a2003c00703fe022444b4027821204c2003c06b000a078c0138007033607fc0458071112e137c2a6811a800f07d40ff821509be15340038103013601c42bc852307fe02aa003c4df0a9a07fc0d8800700e2046a003c14f03ea)))) (q (q (ReplayFast.packedGroup 6 0x1c444e803f0a2e124c15b850f091a131428584af00ea21bc024804703da0424185809f0eb608440c984090eaa010414a80dd023e009c3ab843b06ea0ddc00a409f84a2204c3b8409d811a056401880bb04120bdc007883301ee145c03c809b89260adc394408d82b200c400780bb04120c2c48d86ea806713fc185829505860bdc148803302160aac04684f1069e0dbc193824b07b208cc06e408982b200c400780bb04120bdc07b80790dc100c60188089027e0a72044c08908f1024644280ee811300c421088cd080207d4182845700da04fc23b821304ce0ae4145834b05ce0bb414d88f702ea02b4239818b032101ce04e809b0046013c030849f065e16dc03c85d280d3137c270881f00b31534227809d014a031a026c1c90e8500c60188647061e0bdc02681ff11bd013637580318062028c034804d00b101ae43e8043103e1af42868568809b013423a841d01ad01a623b805900620bdc05180690cea0bac03580730d72010c34d407380e603bc18f86b305221a52039c1b10a16143428b84ff103e124c43e86950d26036448e862c80d307ec034821f123501a60fd81a30922220406480910d210166018867c809b06ec0fa845700d2000a018c1050e9e02a40518031037607b417b830f0636143440f889d11fa00fc02a80590bde000c0a9830f0636142c2a6850d02520134228820d123203c2026c30f0636143440f850b0a9a0fe40dd81f501c21cdc05b8445040a222c1d480f70ed2003420f807100e500c6054804d0ee20bdc3b9820d080a0224018404d85ee0c3c18d850d103e23f402c889d007e142c2a680a9025201343ba85dd01e1013617b830f0636142c05480a303ea0134069809f029e06c410782450eb5034e18782f70636142c2a68205111603ea026c2f7061e0c6c286881f11fa0154287848d02520afc026803103f2083439b80d306e215e4364840907ae0a12018c30f05ee0c6c286881f03da21bc07b8023006203fc2f1404d85ee0c3c18d850d103e23f402c889d007e142c2578205066a21bc07b85e3009902a6054810583da175a054c0a308ea02a43b082f7061e0c6c286881f10fa1d14048806b0eba038c39540a9814611d417b830f0636143440f850b0a9a028c05481050c521d9c035888b0e650416286881f10fa043c0828743040a041a087c7490eca01ac1f48730820b142c2a6830f013601c417b850d103e23f402a887d0a1e123427f821303ea03ec1f48105020f01ac39441058e4e06c42bc852501b20f5c20482850d8903ee285854d061e026c04e82f70a1a207c47e8059113a00fc09485d3009902a617b850d103e23f402c889d007e21f4285854d061e04a417580910e4e171410283470135028e05180a90c8d03e60b686ec8153032c37580a381f6041433e80a305ee02a4185869f01f21a8c2a1867481530c6c286880d06f61a8a051c0fb020a02a4083836505ee0c6c29080a2820f07b4352869d0a6205bc2a5830b0682124c17584b10ce902a61f280a8820b03ec3534101861e0c6c286850b01ee21bc48c82d10046130207fc451123103ee07d82f7061e0c6c28b849311861d6207dc2f703de0c3c18d850d101a15041bd875481f310a41b840d381a61fea04cc30f0636143422781f102de246404c40d9829e128c06c835281e3233c0268878815319fc32184b30d0d028e05480a30a56193a072c67f0a561a1a04fc72b0e6e0bc404f882681c7081403c82bb05aa03da034c14f117a01a4047811281c311fc3a640dd85e220cc14a83d081b70c3446b40d980e21e0206ac0bd0db90336134826d070a0d141a1817c81930c2c1a040b786560cb405b40bd83da0bdc04a40b585ea0ddc1858415034a10fc29985350a761324261880d09b2072c29f83190786070c23140a98d5a0dec32440a386f607bc05140a785261a8a051c6b902de1ab204cc1f1061e21bc06680f681270bdc104830f10de0c6c07b850d0eb2172440f80bf018d005e3ab87590e9e12cc375400f802e003c05d869f0412024c3a840178176005c3aa80110d4501ce1f7844c802f003c05d801700e6026418781fd0146029c08b87ff05221e0c2f58036814f0bdc0f1891705220e8a051c30f08ea078c3ff822505221e1204cc09903fa02a204cc0a1084211d41798365013102861488690813307f447f407380e607f4049c1bb00f7078c10d807b09ea137a03dc2fd037901ce1a881bb03fa01cc03d809303c61a9c10d8173122a05043548309014618bc08688730ce901ce1c0847506ca01cc354409383fa1a9c416864680f70bd417886b080e708940f08646802f02ec007867d061e005c3ad842710b5005e23a8072801f02ec00b800f00221d4202ec2f704120c3c07b886f0636008c023850d101a0172007c0bb002e003c008807a804b009401b407b8eaa02ec039c209061e0bdc07b886f0636008c023850d101a1d642e4805d89d60882007c0170176004400740418be2029a008c2090179003e3aa80bb002e003c00880ba8067010402e809280230bdc187831b0a22123c25f850d103e0824437804704a203dc3a187570b921d6c0e4848905d6050439486c7034a0ddc06480fd002203fa007c2f7061e0c6c288848f0eae003c3a788cd01320e443a0837505260f2a007c2f704a21d6c2e4830f0636143c2468511091e134c286881f0412) (q (ReplayFast.packedGroup 6 0xba028c30f0205013e08b8002809b056400740438472033200cc2930616213400c404184d20e14136403f86160faa01dc1fd0cc100be10682090e11009e03e80648047070410d81a90941005e01186a28007005c3aa800300a2005c0134009851e0dd413f82610582091c199843a800709dc0048051002e000c017875480070c3c17b831b0a1a207c001858f0db21b540c289030412004c43780f7008e02e2017c051061e0bdc18d850d103e01040048017000602f402a8437005e0c3c17b831b0a1a20341bd8717007611d43ac403b861e0bdc18d850d103e02f402a850f091a0c0c3ab803b0ea20a641c482b907ae1c1410480f70e821ca41ba817a80771d5c01f82f7061e0c6c286881f113a00ec05e850f091a1444247870504120dbc43785c90e8201241ba813907920f2c1d8839d06660c9c205843a805f014401780170eb500be18782f70636094402740278dd60c3c026400980120bdc028830f0636143440f8017004d002600b8755002e1bac02c8051002e010417b830f06361434406837b00061d6417b830f0636143440f80bd00aa10dc01f80090e2e00bc3a8403f85261d02017c2f7061e0c6c286881f017a11d402a889d086e00ec01f81ed04ee143c2468511091e134c25f84cf054a04fc2e487410eae1b1c1ba80b30a9e06ac021826507920e741cb82a9005e0d6403b404f8a161534467850d103e0bdc0f680bd113a00fc0274059802e0184028404f809e0162030c2f7061e0c6c286881f0a1604a4001871700c207a40c2890300b6015c02c86f480c3000c17b8717061e0c6c286881f0a1604a40f680bd113a004c02b875b00b31534228820d014a03c2028c0170cf9010e059854f03560f2419f80fd072e10fc1ad8237081612aa010c08f004100c614987fe8047078c1b28657044a1aa200bc01700820bdc011800300a20bdc018864d0d3201ac43e881f09c2143437888330cee0e24359403180060144018864505220c7c286881f101a11ec32880db01da11d4484864e8063010c3484017808200c4351801700820bdc06d805903be018c28b80610926160c31e406386360c7c067807301920f6c0de40618a1a145c406849306f60adc27681c10cc206a423a865e802f010400b803185ee008e152830f0636145c249850d103e07fc07b8861118600c401180030b1a202428e8013009e018401a845a802f0bdc0208063000601e4337868d04f21aec00b86b90352140435e80090d6620cc28b8493011901e603c805901b61aa406782790d4e005c00486a50d3e06a4048407985ee0c7c286881f00c601e43468093101101e618f806300b2191c28b84930a1a203440f837b04be03a40e081a900f20224404868f0127015421b4063814e0bdc18f85170926018c001866f011b097c09f863480c70c7c28b84930a1a2034323837b00b202340e083650352018a046c31f0a2e124c0f0870111f2070402c825f035201e4044813f0c6d022623a813f0c7101e609f863a808301043a7804105ee000c33e830f0636143440f82c88083032c020407383fa195a031c6a708ea1a92020c05905ee018c020831b0d3a07ac00a86a708ea087a031c2f706ca0c6c286881f11aa1a7202cc0030cd50146337863f008619a2020c50d0a2e207c24988d50c92097c15b8631027e1962018c1df0a81009e244874280430c0c1778273007900660cf84150551005e1fb817d047209a41d58218802b235440f850d05b20ab2001c2f702b200c405d80150006005c00740158c8e000e17b80030032056401880bb04120054007830b01ee0c6c03880790a2e171c04d40038032000c0ac80310176003c010817906160c6c28b8493056e1434406881f0a16082407b807510de01240238109017e061c02c803f004e1ddc22784f907ba0402013c20901ee01d4437804708a2009c447402182b200c400780bb00060064104830b01ee0c6c03c851709260adc39b80510e69006601880bb0412005400c80210e96171a010c0190006056401880150376003c185831b00421434285814f0de61bd40c684fa8033000c0ac80310176003c104830b01ee0c6c03c85170dce21fc36e400385ee0564018800f0176005400c8209061603dc18d80790a1a145c40f8493056e23f402a80030e5100660ac8031001e0c2c18d850d103e142c05d820901ee01e400a83f903ea06ec020847500e6053c001801911a2015403180ab10121bd2039c6e504a21ba2020c1590062003c185831b0a1a207c285854d0176082407b8079002a010423a800300aa2024377825101c1010615f86df0dca01bc07c401580820564018801505ee003c05d801781de145c24980168083191c00ac2f702b200c4007830b0636145c249850d103e02ec10480f700ea142c4378049008e010400a82a500e6022202cc0bf00b223f444e85e1018502261048159017e016404a80970b2e030a039c2b70125010617b8159002a079c01880bb04120a94007830b057e21bc18d80f7008e142c286851700f2153440f849300820adc06a889d007e01ca020c01503ce022200ac1590062003c00a88330a2e124c05d8647002f0adc33e4015811a056401880bb002a003c18588330a2e124c15b8016804f105c080401583ea056404e81b1011a0bdc018800f1066143440f88fd00aa144c058828307ae053c05d820901ee) (ReplayFast.packedGroup 5 0x4f400087570012004405d40098d4a000600080bb00120824187847705ee000c0a0800f009a038c077809910de03dc48d850b0a1a14442878049008e01c403a85c90eaa1d6439486c7103e123c24682110362079c1bb85250e9e1024019843b066e1d0a007c0bb04120c3c48d87168013000433e80bb0096013433540018012004c1048477002a07a417b8003009e0504000874f0352003c48081bd0092011c02d80570f1217c4197806f06f90006104830f03d2000417b80430032121c18e83d30a1614342888049008e207c267848f0eaa17243a186c712060dbc09c810b069e06ac4128077064e04b40ad845305a100660008043041207a40ac82f700321ffc03d81bf071212ec3be4013801207a417b85410e09002623b80010012195c33e80150d3a0bdc0fe890509c2207c4818055099a133c26f81a903d2000c21b801303ee0c1434f869110ca0e2414c818303ba08c433a82b905b60a040a383d70722089a004c1e905ee002400c867c80130bdc07785170926002432a401983fa00fa009c67d03fa0f8c353400f861e07fc1704001801e00040658740801f1a2c000c003027a00043ab800f000200c43cb400f8d4a000617b800102b2003c05d88330a1a145c406849300260064104809901961d6200cc00303e6016404280e509f21a141eb81410a5218ac05a8672802711dc17b80030026038c10480f700e2032c3aa83750e5207cc108814f0362149421880c1065a04441c187b8802720cc28b8493010a19f2000c0010026032c00c80bb0e36167c02e871c80330bdc030401380260c7c14986850d76127401e866e8027143440680130cce208c34440138a2e124c01d80bb107619c2000c01301961c5c0008013019611dc3aa8375002a0bdc187831b0a1e123405d82090e521d3c07b80e3033e10fc3a8807108120c5c25240138002000c0fb82f7002614342878517103e123424980230cce1a14166867306ea067c00c84410d020f5c14c84350035008e25880090cc9004e053831e8013078c011400188ee018c065871700020a4c3aa400185ee0c3c18d850d103e240c0c28013002a143c2468511091e134c285804f0e0a08242e487550e9e21bc07b8389006a0124000875102721264022810b0011018e33e81e300c602ec33781fd05260d7a031c1a903c611dc17b800300c610d41eb80af01920c6c12e850f093a1234456406383520a344794061861e0c6c286880d00c1016634481e300b2050431c406190461d6201dc5170926143440688230076241200dc3050572006c15a403d920a205442e402188b20c5c14c85fb00fe020c010803c80b307f410b402f83fe))) (q (q (ReplayFast.packedGroup 4 0x402888028027001c00d800f006601440048049002500f601d814104ce001412d84030081007e11e801f000900ee01e8305060600ec002403d800e04f400d800300120004007844f03ca086c26f84e1014a0054180802508c20a64028403b89ae11e2018c03f007a011c022842f000e00c440682cb007500ce019803f00860c041cf85650003000444d404980021b0a023c0010e5d011600087628087000434b403f80021a0a01ec0010e8d00ee000876a806b00042fa403380021ada018c0010edd008e00086cc8043000437c401b80021e3a00cc0010f0d005e000877e802b0004385401383fe0c040f187c900d2037a008c0010f2100160008004800f0004003400f80021e4a004c0010ea5000e3508001800604f40078009061e000417b80110636004c3ac4011861e0bdc23a875b00220c6a009c1f1089e142c05d8209014a01743aa40118a1612bc42b81890175003e0658009800604f4004867d0002078c00b84750022195c00981fd01a2086c00784e70cd61364419804c802311d4008401385ee01cc47f40098cfa000c09e800880230c2c064804d0d4e008433581eb0d39003e35381eb04f21a72004c00100120c2c06483cf009a195c351866b03fa06f4095805500be1a9c1ae869c8013078c17b86570d4602840ee40018006) (ReplayFast.packedGroup 3 0xfec2948000801b056418182a5002600341588578804f002c002815906060b9401d82a5028204f40dd81b1010e004c079800d005600b4033400d84ce09a441f826c801700140f9803b007a08ec00f8141027a009c14c82a105721ec41fa802f0052003404380c5005a090c02981270016232c0758038801b048c045829700720ba413a800d06ce093c1b1402f836221d2013c00503e60564003803d007610dc00f82a5028204f401882b90f620f5c009801b0362009c00780330246022c18080810016023c07a8009005e1eba018c00503e605641528141027a0abc29480130376022c0388001800e04f400d80310066)) (q (ReplayFast.packedGroup 2 0x173c2b287af0022005c150842307220f5c22e801d0719002e09e81410046001400384790376000408b801301ce043400d8003001200d4007800b0029004e092816b067a08a400b400d900a0d52005c051006d0006000806d000900060a0813d0076007c00582e5060600140f98027011601c40798297001a) (ReplayFast.packedGroup 1 0x3800f0036000c000800903fe080c0104001803604f400a8003028200140118007001600041048009006a003c00c81e505f6009420c800d00a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14003 : (runProg 6 (evenMask 217) (s14003,get4 s14003 0) p14003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h80 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s14003 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1557 29),Z2991,(R (R Z4643 u39 39) u103 103)⟩,⟨(R u76 Z546 76),Z1945,Z3320,(R (R Z5262 u79 79) u96 96)⟩,⟨(R u88 Z1016 88),(R u45 (R u14 Z2339 14) 45),Z3719,(R Z5521 u96 96)⟩,⟨Z1380,Z2668,(R Z4246 u79 79),(R (R (R Z5792 u39 39) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z90 1),(R u49 (R u1 Z1669 1) 49),Z3029,(R Z4702 u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2122 109),Z3413,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112)⟩,⟨(R Z1119 u24 24),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3794,(R Z5633 u112 112)⟩,⟨Z1418,Z2749,(R Z4427 u96 96),(R Z5856 u112 112)⟩⟩,⟨⟨(R u14 Z265 14),Z1756,(R (R Z3078 u44 44) u64 64),(R Z5210 u79 79)⟩,⟨Z927,Z2209,Z3517,(R Z5347 u112 112)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u49 Z2531 49),Z3868,(R (R (R Z5709 u39 39) u96 96) u103 103)⟩,⟨(R u29 Z1468 29),Z2841,(R Z4494 u112 112),(R (R Z6643 u44 44) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),(R Z1839 u44 44),(R Z3181 u64 64),(R Z5233 u79 79)⟩,⟨Z985,(R u109 Z2313 109),Z3615,(R (R Z5446 u39 39) u103 103)⟩,⟨Z1323,(R u113 Z2604 113),(R Z4190 u79 79),(R Z5735 u96 96)⟩,⟨(R u29 Z1502 29),Z2958,(R Z4545 u96 96),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u29 Z1567 29),Z2999,Z4651⟩,⟨(R u80 (R u76 Z603 76) 80),(R (R Z1974 u70 70) u104 104),Z3327,(R (R Z5266 u79 79) u96 96)⟩,⟨(R u29 Z1044 29),Z2382,Z3756,(R Z5541 u96 96)⟩,⟨Z1395,(R u49 Z2688 49),(R (R Z4282 u39 39) u103 103),(R (R (R Z5819 u39 39) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),(R u113 (R u65 Z1695 65) 113),Z3035,(R Z5196 u79 79)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2157 u44 44),Z3452,(R (R (R Z5291 u39 39) u79 79) u103 103)⟩,⟨Z1148,(R u49 Z2505 49),Z3830,(R (R (R Z5655 u39 39) u96 96) u103 103)⟩,⟨Z1426,Z2768,Z4443,(R Z5978 u68 68)⟩⟩,⟨⟨Z317,(R Z1787 u39 39),(R u128 Z3091 128),(R Z5215 u79 79)⟩,⟨Z941,(R Z2236 u108 108),Z3536,(R Z5372 u96 96)⟩,⟨(R u29 Z1261 29),(R u113 Z2553 113),Z3878,(R (R Z5721 u96 96) u120 120)⟩,⟨(R u29 Z1476 29),(R (R Z2865 u24 24) u64 64),(R (R (R Z4521 u39 39) u96 96) u103 103),(R Z6795 u68 68)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z1866 u68 68) u104 104) u108 108),Z3211,(R Z5238 u79 79)⟩,⟨Z992,(R u109 Z2319 109),Z3619,Z5453⟩,⟨Z1330,(R u113 Z2616 113),(R Z4200 u79 79),(R Z5742 u96 96)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z2964,(R (R Z4560 u39 39) u103 103),Z7307⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1592 93),Z3006,Z4666⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z2044,Z3337,(R (R (R Z5277 u39 39) u79 79) u103 103)⟩,⟨(R u93 Z1077 93),(R u45 Z2394 45),Z3761,(R Z5578 u112 112)⟩,⟨Z1408,Z2734,(R Z4326 u96 96),(R (R (R Z5829 u39 39) u103 103) u112 112)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1712,Z3043,(R Z5201 u79 79)⟩,⟨Z883,Z2179,Z3458,(R Z5296 u79 79)⟩,⟨(R Z1169 u24 24),(R u113 Z2512 113),Z3854,(R (R Z5659 u96 96) u120 120)⟩,⟨(R u76 Z1442 76),Z2791,Z4458,Z6426⟩⟩,⟨⟨(R u1 Z414 1),Z1800,(R u45 (R u29 Z3121 29) 45),(R Z5220 u79 79)⟩,⟨Z955,(R Z2240 u108 108),Z3566,(R (R Z5408 u112 112) u120 120)⟩,⟨(R u93 Z1286 93),(R u113 Z2557 113),Z3882,(R (R (R Z5726 u39 39) u96 96) u103 103)⟩,⟨(R u93 Z1485 93),(R u113 Z2921 113),(R Z4527 u96 96),(R (R (R Z6811 u44 44) u68 68) u108 108)⟩⟩,⟨⟨Z512,(R u109 Z1905 109),(R u128 Z3243 128),(R Z5245 u79 79)⟩,⟨Z999,(R u45 Z2330 45),Z3644,(R Z5461 u96 96)⟩,⟨Z1356,Z2639,(R Z4220 u79 79),(R (R Z5747 u96 96) u120 120)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z2978,(R (R Z4621 u39 39) u103 103),Z7495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1629 u16 16) u64 64),Z3016,Z4686⟩,⟨(R (R Z745 u13 13) u16 16),(R u109 Z2110 109),Z3372,(R (R Z5281 u79 79) u120 120)⟩,⟨Z1101,(R (R Z2456 u44 44) u64 64),Z3765,(R (R Z5603 u96 96) u112 112)⟩,⟨Z1412,Z2745,(R Z4378 u96 96),(R Z5838 u112 112)⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),Z1749,Z3056,(R Z5206 u79 79)⟩,⟨Z901,(R Z2185 u108 108),Z3465,(R (R Z5307 u79 79) u120 120)⟩,⟨(R Z1173 u24 24),(R u113 Z2521 113),Z3861,(R (R (R Z5682 u39 39) u103 103) u112 112)⟩,⟨(R u76 Z1453 76),Z2805,(R Z4471 u96 96),(R (R Z6630 u44 44) u108 108)⟩⟩,⟨⟨(R u14 Z466 14),Z1819,(R u109 (R u93 Z3147 93) 109),(R Z5228 u79 79)⟩,⟨Z979,(R u45 Z2302 45),Z3591,(R Z5432 u96 96)⟩,⟨Z1307,(R u49 Z2586 49),Z3923,(R (R (R Z5730 u39 39) u96 96) u103 103)⟩,⟨(R u93 Z1493 93),Z2949,(R (R Z4538 u96 96) u120 120),(R (R (R Z6841 u44 44) u68 68) u108 108)⟩⟩,⟨⟨Z531,Z1936,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R Z5255 u79 79)⟩,⟨Z1009,(R u45 Z2335 45),Z3708,(R (R (R Z5483 u39 39) u103 103) u112 112)⟩,⟨Z1360,Z2647,(R Z4232 u79 79),(R (R Z5779 u112 112) u120 120)⟩,⟨Z1553,Z2985,(R (R (R Z4631 u39 39) u103 103) u112 112),(R (R Z7581 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7749 u44 44) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1564 29),Z2992,(R (R Z4646 u39 39) u103 103)⟩,⟨(R u76 Z547 76),(R Z1971 u104 104),Z3321,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨(R u88 Z1022 88),(R u109 Z2360 109),Z3724,(R Z5527 u112 112)⟩,⟨Z1381,(R Z2675 u120 120),(R Z4248 u79 79),(R (R Z5794 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z99 1),(R u49 (R u1 Z1675 1) 49),Z3031,(R Z4705 u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2133,Z3417,(R (R (R (R Z5288 u39 39) u79 79) u103 103) u120 120)⟩,⟨(R u88 Z1122 88),(R u49 Z2493 49),Z3801,(R (R Z5643 u112 112) u120 120)⟩,⟨Z1420,Z2750,Z4434,(R (R Z5863 u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z1761,(R u128 Z3079 128),(R (R Z5211 u79 79) u96 96)⟩,⟨Z932,(R Z2210 u44 44),Z3521,(R Z5358 u112 112)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R u113 Z2549 113),Z3873,(R (R (R Z5717 u39 39) u96 96) u103 103)⟩,⟨(R u29 Z1469 29),Z2843,Z4506,(R Z6765 u68 68)⟩⟩,⟨⟨(R u76 Z488 76),(R Z1843 u44 44),(R Z3182 u64 64),(R Z5234 u79 79)⟩,⟨Z988,(R u109 Z2314 109),Z3616,(R Z5449 u112 112)⟩,⟨Z1327,(R u113 Z2613 113),(R Z4194 u79 79),(R (R Z5738 u96 96) u112 112)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z2959,(R Z4549 u96 96),(R (R (R Z7017 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u29 Z1568 29),Z3002,(R Z4654 u112 112)⟩,⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z1976 u70 70) u104 104),Z3331,(R (R (R Z5269 u39 39) u79 79) u103 103)⟩,⟨(R u29 Z1057 29),(R u45 Z2383 45),Z3758,(R (R (R Z5561 u39 39) u103 103) u112 112)⟩,⟨Z1401,Z2705,Z4286,(R (R (R Z5823 u39 39) u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 (R u65 Z1701 65) 113),Z3037,(R (R Z5197 u79 79) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2158 u44 44),Z3454,(R (R Z5293 u79 79) u112 112)⟩,⟨Z1160,(R u113 Z2506 113),Z3835,(R Z5656 u96 96)⟩,⟨Z1428,Z2777,Z4446,(R Z6006 u68 68)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z1788 u39 39),(R u128 Z3096 128),(R (R Z5217 u79 79) u112 112)⟩,⟨Z944,(R Z2237 u108 108),Z3540,(R Z5377 u112 112)⟩,⟨(R u29 Z1267 29),(R u113 Z2554 113),Z3879,(R Z5722 u96 96)⟩,⟨(R u29 Z1477 29),(R (R Z2866 u24 24) u64 64),(R (R (R Z4522 u39 39) u96 96) u103 103),(R (R (R Z6799 u44 44) u68 68) u108 108)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z3234 u64 64),(R (R (R Z5239 u39 39) u79 79) u103 103)⟩,⟨Z993,(R u109 Z2322 109),Z3620,(R (R (R Z5456 u39 39) u96 96) u103 103)⟩,⟨Z1348,(R u113 Z2617 113),(R Z4202 u79 79),(R (R (R Z5743 u96 96) u112 112) u120 120)⟩,⟨(R u29 Z1507 29),Z2965,(R (R Z4589 u39 39) u103 103),Z7314⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 Z1594 93),Z3008,Z4671⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z2047,Z3339,(R Z5278 u79 79)⟩,⟨(R u93 Z1082 93),(R u45 Z2395 45),Z3762,(R Z5579 u112 112)⟩,⟨Z1409,Z2736,(R Z4349 u112 112),(R (R (R Z5830 u39 39) u103 103) u112 112)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z1723,Z3044,(R (R Z5203 u79 79) u112 112)⟩,⟨Z894,Z2182,Z3460,(R (R Z5299 u79 79) u120 120)⟩,⟨(R Z1170 u24 24),(R u113 Z2514 113),Z3858,(R Z5660 u96 96)⟩,⟨Z1443,Z2794,Z4462,(R (R Z6507 u44 44) u108 108)⟩⟩,⟨⟨Z455,(R Z1814 u103 103),(R u45 (R u29 Z3124 29) 45),(R Z5221 u79 79)⟩,⟨Z967,(R u45 Z2297 45),Z3572,(R Z5409 u112 112)⟩,⟨(R u93 Z1287 93),(R u113 Z2558 113),Z3884,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112)⟩,⟨(R u93 Z1486 93),(R u113 Z2934 113),(R Z4529 u96 96),(R Z6812 u68 68)⟩⟩,⟨⟨Z524,(R u109 Z1906 109),Z3263,(R (R Z5247 u79 79) u96 96)⟩,⟨Z1003,(R u45 Z2331 45),Z3651,(R Z5462 u96 96)⟩,⟨Z1357,Z2644,(R (R (R Z4222 u39 39) u79 79) u103 103),(R (R Z5749 u96 96) u120 120)⟩,⟨(R u93 Z1531 93),Z2979,(R (R Z4622 u39 39) u103 103),(R (R Z7515 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1630 u16 16) u24 24) u64 64),Z3018,Z4691⟩,⟨(R (R Z747 u13 13) u16 16),(R u109 Z2115 109),Z3384,(R Z5282 u79 79)⟩,⟨Z1105,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3771,(R (R Z5604 u96 96) u120 120)⟩,⟨Z1413,Z2746,(R Z4401 u112 112),(R (R Z5843 u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z1752,(R (R Z3073 u44 44) u64 64),(R Z5207 u79 79)⟩,⟨Z908,(R Z2186 u108 108),Z3467,(R (R Z5308 u79 79) u120 120)⟩,⟨(R Z1200 u71 71),(R u49 Z2525 49),Z3863,(R Z5688 u112 112)⟩,⟨(R u76 Z1455 76),Z2828,Z4486,(R (R Z6631 u44 44) u108 108)⟩⟩,⟨⟨(R u14 Z476 14),Z1822,(R u109 (R u93 Z3150 93) 109),(R (R Z5230 u79 79) u112 112)⟩,⟨Z980,(R u45 Z2303 45),Z3596,(R Z5438 u112 112)⟩,⟨Z1315,(R u49 Z2588 49),Z3927,(R (R (R Z5731 u39 39) u96 96) u103 103)⟩,⟨(R u93 Z1496 93),Z2950,(R (R Z4539 u96 96) u120 120),(R (R (R Z6849 u44 44) u68 68) u108 108)⟩⟩,⟨⟨(R Z536 u12 12),Z1937,Z3317,(R Z5257 u79 79)⟩,⟨(R Z1010 u24 24),(R u45 (R u14 Z2336 14) 45),Z3710,(R (R Z5499 u112 112) u120 120)⟩,⟨Z1370,Z2648,(R (R Z4234 u79 79) u112 112),(R Z5780 u112 112)⟩,⟨(R u29 Z1554 29),Z2988,(R (R (R Z4632 u39 39) u103 103) u112 112),Z7582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1565 29),Z2996,(R (R Z4648 u39 39) u103 103)⟩,⟨(R u76 Z548 76),(R (R Z1972 u70 70) u104 104),Z3323,(R (R (R Z5264 u79 79) u96 96) u120 120)⟩,⟨(R u88 Z1026 88),(R u109 Z2361 109),Z3733,(R (R (R Z5534 u39 39) u96 96) u103 103)⟩,⟨Z1382,(R Z2676 u120 120),(R Z4252 u79 79),(R (R Z5795 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z100 1),(R u49 (R u1 Z1678 1) 49),Z3032,Z4722⟩,⟨(R u49 (R u1 Z849 1) 49),Z2136,Z3427,(R (R (R Z5289 u39 39) u79 79) u103 103)⟩,⟨(R u88 Z1134 88),(R u49 Z2497 49),Z3823,(R Z5644 u112 112)⟩,⟨Z1422,Z2752,(R (R Z4438 u39 39) u103 103),(R (R Z5864 u112 112) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z1762,(R u128 Z3085 128),(R Z5213 u79 79)⟩,⟨Z933,(R Z2211 u44 44),Z3528,(R Z5364 u96 96)⟩,⟨Z1254,(R u113 Z2550 113),Z3874,(R Z5718 u96 96)⟩,⟨(R u29 Z1472 29),Z2846,(R Z4517 u96 96),(R Z6768 u68 68)⟩⟩,⟨⟨(R u76 Z489 76),(R Z1844 u44 44),(R u128 Z3195 128),(R Z5235 u79 79)⟩,⟨Z989,(R u109 Z2315 109),Z3617,(R Z5450 u120 120)⟩,⟨Z1328,(R u113 Z2614 113),(R Z4196 u79 79),(R (R Z5739 u96 96) u120 120)⟩,⟨(R u29 Z1504 29),Z2961,(R Z4551 u96 96),Z7216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u29 Z1569 29),Z3003,Z4662⟩,⟨(R u109 (R u93 Z663 93) 109),Z2041,Z3333,(R (R Z5273 u79 79) u120 120)⟩,⟨Z1065,(R u45 Z2385 45),Z3759,(R Z5567 u112 112)⟩,⟨Z1404,(R u113 Z2713 113),Z4317,(R (R (R Z5824 u39 39) u103 103) u120 120)⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),(R u113 (R u65 Z1704 65) 113),Z3038,(R Z5199 u79 79)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2159 u44 44),Z3455,(R (R Z5294 u79 79) u120 120)⟩,⟨Z1164,(R u113 Z2507 113),Z3843,(R Z5657 u96 96)⟩,⟨Z1431,Z2780,Z4447,Z6350⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z1791 u39 39),(R Z3102 u108 108),(R (R Z5218 u79 79) u120 120)⟩,⟨Z953,(R Z2238 u108 108),Z3559,(R (R (R Z5392 u39 39) u103 103) u112 112)⟩,⟨Z1278,(R u113 Z2555 113),Z3880,(R Z5724 u96 96)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R u49 Z2908 49),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z6800 u68 68)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z3235 u64 64),(R (R Z5242 u79 79) u112 112)⟩,⟨Z997,(R u109 Z2324 109),Z3633,(R Z5458 u96 96)⟩,⟨Z1354,Z2628,(R Z4206 u79 79),(R (R Z5744 u96 96) u112 112)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z2967,(R (R Z4590 u39 39) u103 103),Z7490⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1627 u16 16) u24 24),Z3009,(R Z4674 u112 112)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R u45 Z2084 45),Z3351,(R Z5279 u79 79)⟩,⟨(R u93 Z1083 93),(R u45 Z2398 45),Z3763,(R Z5593 u112 112)⟩,⟨Z1410,Z2737,(R Z4354 u120 120),(R (R (R Z5831 u39 39) u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z1735,Z3046,(R (R Z5204 u79 79) u120 120)⟩,⟨Z896,(R Z2183 u108 108),Z3462,(R (R (R Z5303 u79 79) u112 112) u120 120)⟩,⟨(R Z1171 u24 24),(R u113 Z2515 113),Z3859,(R Z5661 u96 96)⟩,⟨(R u76 Z1447 76),Z2796,Z4467,(R (R Z6543 u44 44) u108 108)⟩⟩,⟨⟨Z459,(R Z1817 u103 103),(R u45 (R u29 Z3125 29) 45),(R (R Z5224 u79 79) u96 96)⟩,⟨Z970,(R u45 Z2298 45),Z3575,(R Z5420 u96 96)⟩,⟨(R u93 Z1292 93),(R u49 Z2576 49),Z3885,(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120)⟩,⟨(R u93 Z1489 93),Z2942,(R Z4531 u96 96),(R (R (R Z6832 u44 44) u68 68) u108 108)⟩⟩,⟨⟨Z525,(R u109 Z1917 109),(R u128 Z3291 128),(R (R (R Z5250 u39 39) u79 79) u103 103)⟩,⟨Z1004,(R u45 Z2332 45),Z3656,(R Z5463 u96 96)⟩,⟨Z1358,Z2645,(R (R (R Z4223 u39 39) u79 79) u103 103),(R Z5751 u96 96)⟩,⟨(R u93 Z1533 93),Z2982,(R (R (R Z4629 u39 39) u103 103) u112 112),Z7516⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1631 u16 16) u24 24) u64 64),Z3021,(R (R Z4693 u112 112) u120 120)⟩,⟨(R (R Z748 u13 13) u16 16),(R u109 Z2116 109),Z3385,(R (R (R Z5285 u39 39) u79 79) u103 103)⟩,⟨Z1114,(R (R Z2459 u16 16) u64 64),Z3773,(R Z5606 u96 96)⟩,⟨Z1414,Z2747,Z4422,(R Z5844 u112 112)⟩⟩,⟨⟨(R u14 Z256 14),Z1753,(R (R Z3075 u44 44) u64 64),(R Z5208 u79 79)⟩,⟨Z923,(R Z2188 u108 108),Z3488,(R (R Z5309 u79 79) u120 120)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R u49 Z2527 49),Z3864,(R Z5699 u112 112)⟩,⟨(R u76 Z1459 76),Z2831,Z4487,(R (R Z6635 u44 44) u108 108)⟩⟩,⟨⟨(R u14 Z477 14),Z1825,(R u109 (R u93 Z3151 93) 109),(R (R Z5231 u79 79) u120 120)⟩,⟨Z983,(R u45 Z2304 45),Z3613,(R Z5443 u96 96)⟩,⟨Z1316,(R u49 Z2590 49),(R (R Z3943 u39 39) u103 103),(R Z5732 u96 96)⟩,⟨(R u93 Z1499 93),Z2952,(R Z4541 u96 96),(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108)⟩⟩,⟨⟨(R u76 Z541 76),Z1940,Z3318,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103)⟩,⟨(R Z1011 u24 24),(R u45 Z2337 45),Z3715,(R Z5500 u112 112)⟩,⟨Z1374,Z2651,(R (R Z4236 u79 79) u112 112),(R (R Z5790 u39 39) u103 103)⟩,⟨(R u29 Z1555 29),Z2989,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1566 29),Z2997,Z4650⟩,⟨(R u80 (R u76 Z597 76) 80),(R (R Z1973 u70 70) u104 104),Z3325,(R (R Z5265 u79 79) u96 96)⟩,⟨Z1042,(R u109 Z2363 109),Z3735,(R (R Z5537 u96 96) u112 112)⟩,⟨Z1394,(R Z2677 u120 120),(R Z4271 u96 96),(R (R (R Z5818 u39 39) u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u49 (R u1 Z1679 1) 49),Z3033,Z4727⟩,⟨(R u49 (R u1 Z850 1) 49),Z2156,Z3451,(R (R (R Z5290 u39 39) u79 79) u103 103)⟩,⟨(R Z1146 u70 70),(R u49 Z2502 49),Z3829,(R Z5654 u96 96)⟩,⟨Z1424,Z2754,Z4442,(R Z5974 u68 68)⟩⟩,⟨⟨Z314,Z1773,(R u128 Z3089 128),(R (R (R Z5214 u39 39) u79 79) u103 103)⟩,⟨Z936,(R Z2212 u44 44),Z3531,(R (R (R Z5365 u39 39) u96 96) u103 103)⟩,⟨(R u29 Z1255 29),(R u113 Z2551 113),Z3875,(R (R Z5720 u96 96) u112 112)⟩,⟨(R u29 Z1474 29),(R (R Z2862 u24 24) u64 64),(R Z4520 u96 96),(R Z6793 u68 68)⟩⟩,⟨⟨Z495,Z1847,Z3209,(R (R Z5236 u79 79) u96 96)⟩,⟨Z991,(R u109 Z2318 109),Z3618,Z5452⟩,⟨Z1329,(R u113 Z2615 113),(R Z4198 u79 79),(R Z5740 u96 96)⟩,⟨(R u29 Z1505 29),Z2962,(R (R Z4558 u39 39) u103 103),(R (R Z7275 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u93 Z1590 93),Z3005,Z4663⟩,⟨(R u109 (R u93 Z664 93) 109),Z2042,Z3335,(R Z5274 u79 79)⟩,⟨(R u93 Z1076 93),(R u45 Z2386 45),Z3760,(R (R Z5577 u112 112) u120 120)⟩,⟨Z1407,Z2731,(R Z4325 u96 96),(R (R (R (R Z5828 u39 39) u103 103) u112 112) u120 120)⟩⟩,⟨⟨Z151,(R u113 (R u65 Z1705 65) 113),Z3042,(R (R (R Z5200 u39 39) u79 79) u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2170,Z3456,(R Z5295 u79 79)⟩,⟨Z1167,(R u113 Z2510 113),Z3852,(R (R Z5658 u96 96) u112 112)⟩,⟨Z1441,Z2787,(R Z4450 u112 112),Z6378⟩⟩,⟨⟨(R u1 Z408 1),Z1799,(R u45 (R u29 Z3115 29) 45),(R Z5219 u79 79)⟩,⟨Z954,(R Z2239 u108 108),Z3564,(R Z5398 u112 112)⟩,⟨(R u93 Z1281 93),(R u113 Z2556 113),Z3881,(R (R (R Z5725 u39 39) u96 96) u103 103)⟩,⟨(R u93 Z1484 93),Z2916,(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z6807 u68 68)⟩⟩,⟨⟨(R Z510 u78 78),(R u45 Z1879 45),(R u128 Z3242 128),(R (R Z5243 u79 79) u120 120)⟩,⟨Z998,(R u109 Z2328 109),Z3639,(R (R Z5460 u96 96) u120 120)⟩,⟨Z1355,Z2633,(R Z4216 u79 79),(R (R Z5745 u96 96) u112 112)⟩,⟨(R u29 Z1509 29),Z2968,(R Z4604 u112 112),(R (R Z7494 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1628 u24 24) u64 64),Z3011,Z4683⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R u45 Z2089 45),Z3352,(R (R Z5280 u79 79) u112 112)⟩,⟨Z1095,(R u109 Z2420 109),Z3764,(R (R (R Z5600 u39 39) u96 96) u103 103)⟩,⟨Z1411,Z2738,Z4361,(R (R (R Z5832 u39 39) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z1737,Z3049,(R Z5205 u79 79)⟩,⟨Z898,(R Z2184 u108 108),Z3463,(R (R Z5305 u79 79) u112 112)⟩,⟨(R Z1172 u24 24),(R u113 Z2519 113),Z3860,(R Z5662 u96 96)⟩,⟨(R u76 Z1449 76),Z2802,(R Z4469 u96 96),(R (R Z6575 u44 44) u108 108)⟩⟩,⟨⟨(R u14 Z465 14),Z1818,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5227 u39 39) u79 79) u103 103)⟩,⟨Z971,(R u45 Z2300 45),Z3589,(R Z5426 u112 112)⟩,⟨(R u93 Z1293 93),(R u49 Z2577 49),Z3886,(R (R (R Z5729 u39 39) u96 96) u103 103)⟩,⟨(R u93 Z1490 93),Z2946,(R (R Z4536 u96 96) u112 112),(R Z6833 u68 68)⟩⟩,⟨⟨Z529,Z1924,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R (R Z5254 u79 79) u120 120)⟩,⟨Z1005,(R u45 (R u14 Z2333 14) 45),Z3672,(R (R Z5473 u39 39) u103 103)⟩,⟨Z1359,Z2646,(R Z4226 u79 79),(R Z5752 u96 96)⟩,⟨(R u93 Z1535 93),Z2984,(R (R (R Z4630 u39 39) u103 103) u112 112),(R (R Z7550 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3028,(R Z4698 u112 112)⟩,⟨Z830,(R u109 Z2121 109),Z3412,(R (R (R Z5286 u39 39) u79 79) u103 103)⟩,⟨(R Z1117 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3774,(R (R (R Z5627 u39 39) u103 103) u112 112)⟩,⟨Z1417,Z2748,(R Z4425 u96 96),(R Z5846 u112 112)⟩⟩,⟨⟨(R u14 Z264 14),Z1755,(R (R Z3077 u44 44) u64 64),(R Z5209 u79 79)⟩,⟨Z926,Z2189,Z3512,(R Z5322 u112 112)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R u49 Z2528 49),Z3866,(R Z5701 u112 112)⟩,⟨(R Z1461 u96 96),(R (R Z2836 u103 103) u120 120),Z4491,(R (R Z6639 u44 44) u108 108)⟩⟩,⟨⟨(R u14 Z478 14),Z1831,Z3158,(R Z5232 u79 79)⟩,⟨Z984,(R u45 (R Z2312 u13 13) 45),Z3614,Z5445⟩,⟨Z1317,(R u113 Z2603 113),Z3947,(R (R Z5733 u96 96) u112 112)⟩,⟨(R u29 Z1501 29),Z2953,(R Z4543 u96 96),(R (R (R Z6994 u44 44) u70 70) u108 108)⟩⟩,⟨⟨(R u76 Z542 76),Z1943,Z3319,(R (R Z5261 u79 79) u96 96)⟩,⟨(R Z1014 u24 24),(R u45 (R u14 Z2338 14) 45),Z3716,(R Z5516 u112 112)⟩,⟨Z1376,Z2662,(R Z4242 u79 79),(R (R (R Z5791 u39 39) u103 103) u112 112)⟩,⟨(R u29 Z1556 29),Z2990,(R (R Z4642 u39 39) u103 103),(R (R Z7734 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14003 ok14003)
