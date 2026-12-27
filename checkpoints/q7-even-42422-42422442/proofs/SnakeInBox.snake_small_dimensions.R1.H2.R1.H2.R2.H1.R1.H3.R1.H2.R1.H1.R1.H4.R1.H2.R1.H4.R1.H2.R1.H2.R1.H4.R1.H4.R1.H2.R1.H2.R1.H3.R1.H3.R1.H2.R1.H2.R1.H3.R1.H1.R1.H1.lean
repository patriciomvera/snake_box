import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 8707800032884510294036) (lf 57349)) (node (lf 130303739125901) (lf 109964249645128) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 112161863598126) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338137) (lf 1062977065811017832) (lf 6510338137) (lf 6510338137))) (node (node (lf 13624270987) (lf 3408207) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 12148170899) (lf 918820090991149084) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 138550679928886) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 1062940780652232742) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 819740898585133084) (lf 9002983976757023670310) (lf 99516339626117)) (node (lf 1515577) (lf 109956397858846) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 85221681725454) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 7674521151578461880332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 13087637548) (lf 8560226107782356140102) (lf 319523)) (node (lf 12685058221) (lf 954875276826345512) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509781) (lf 936833944711200790) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121032793) (lf 9076536752677232869390) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597587) (lf 3162407) (lf 6789149499130388987926) (lf 1597587)) (node (lf 26941189349415) (lf 116553870327875) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 136351119769646) (lf 57729796874309) (lf 57729796874309)) (node (lf 942147) (lf 675618018558132238) (lf 942147) (lf 942147))) (node (node (lf 112711552835717) (lf 3277145) (lf 8560118002699601379364) (lf 112711552835717)) (node (lf 99517816152213) (lf 9150449837458353291292) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806791) (lf 13422411848) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751456828358694338600) (lf 1062950676256882744) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118209782145171) (lf 10939072542) (lf 8560181059691454447664) (lf 118209782145171)) (node (lf 8120705081) (lf 1135023662652096542) (lf 8120705081) (lf 8120705081)) (node (lf 9002984002601856041108) (lf 698136016963354636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641074869) (lf 7305703363693911605260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1026919682161262724) (lf 900818892459933748) (lf 9076861061328427384936) (lf 1026919682161262724)) (node (lf 12819292335) (lf 1117015860944044072) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 1044925283906158628) (lf 761931) (lf 761931)) (node (lf 1121531563521802424) (lf 7674674275065304383502) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 8707691947592964833302) (lf 11074183301)) (node (lf 105015240155279) (lf 1117009263874179139) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 9298113875234985246772) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 891794099207192596) (lf 1990819) (lf 1990819))) (node (node (lf 95667109314694) (lf 3211625) (lf 9002947946860493013028) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 5234819102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 117661435084876) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 1044949471886901328) (lf 16040943787) (lf 16040943787))) (node (node (lf 153937533927446) (lf 123151745310750) (lf 9002893914660080746552) (lf 153937533927446)) (node (lf 516147) (lf 11543085096) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 738675560569667598) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 8560262104693537964044) (lf 16712130803) (lf 16712130803))) (node (node (lf 26940786663461) (lf 954863182198366262) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 105564659515436) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 936845489918836784) (lf 1810525) (lf 1810525)) (node (lf 16510730430) (lf 6051207677487115059220) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 9002947939163911618582) (lf 13355835527)) (node (lf 3288719401) (lf 16644595832) (lf 3288719401) (lf 3288719401)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1098960781578240022) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3187075) (lf 8707655927592038826022) (lf 10134659219)) (node (lf 135802505339063) (lf 1135002771930857502) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 123159530176596) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413527748780) (lf 6493893502061884063756) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14832345229) (lf 1597480) (lf 9076843020541638803512) (lf 14832345229)) (node (lf 855787295240175770) (lf 1008906378532012072) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 66526426882133) (lf 747682760227078164) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147509) (lf 7674521152677973508110) (lf 8121147509) (lf 8121147509))) (node (node (lf 11745452171) (lf 954868679756505152) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 972885282054144068) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 9076897043945958047764) (lf 1138821)) (node (lf 103915728511117) (lf 13422362691) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 11677581358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321433) (lf 666609719791747084) (lf 15101321433) (lf 15101321433))) (node (node (lf 5167489035) (lf 3211601) (lf 7305703376888051138596) (lf 5167489035)) (node (lf 8929043885775664726162) (lf 7084324429206577840156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 9150503900445091135552) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 882802293115224112) (lf 15638257831) (lf 15638257831))) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 7305739412282139934768) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1008918473160097822) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 91269868093478) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 6493992581253686394892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1400995) (lf 864786790463569966) (lf 9076861042636729712710) (lf 1400995)) (node (lf 16980091053) (lf 1117004865827602472) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930391) (lf 1071941933532561430) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 8707610878401625505806) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 7231916392896497319958) (lf 2483134469)) (node (lf 61026184060943) (lf 1335374) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 819754093462863924) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 828740405889007630) (lf 1925349) (lf 1925349))) (node (node (lf 918828891447050372) (lf 3473755) (lf 7674728330355460833316) (lf 918828891447050372)) (node (lf 103916265447573) (lf 112160655638556) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028197523471) (lf 8265105225299742343240) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899593) (lf 891820487486259268) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117659959222418) (lf 100066497314846) (lf 8707800048277673082928) (lf 117659959222418)) (node (lf 136902151184567) (lf 15033171998) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106587207) (lf 747682759690207244) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 7305739392490930634764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88858040197222780681601030) (lf 963869282075697204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362543153) (lf 1135043453861691432) (lf 4362543153) (lf 4362543153)) (node (lf 104576584825608356753915930) (lf 828753601303609382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 7674728318260832927758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 7674728322658879438870) (lf 1543626759)) (node (lf 131403384971407) (lf 1008923970718318659) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668971721) (lf 136351522422836) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1062930885047582740) (lf 7852597349) (lf 7852597349))) (node (node (lf 11678113926) (lf 3244399) (lf 9002983975657512042532) (lf 11678113926)) (node (lf 65424767508519) (lf 138546786926622) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632502292552) (lf 138552156323916) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68726792233005) (lf 1044953869933412440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286299) (lf 136347495456798) (lf 9002902921859335503928) (lf 1286299)) (node (lf 1007667) (lf 11677319208) (lf 1007667) (lf 1007667)) (node (lf 118211661586583) (lf 792711607997562894) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 9003056020057410568204) (lf 16712130775) (lf 16712130775))) (node (node (lf 57727649128487) (lf 1008906383028650038) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 109962706092076) (lf 1728707) (lf 1728707)) (node (lf 6510321693) (lf 1071953478740197424) (lf 6510321693) (lf 6510321693)) (node (lf 8389599329) (lf 7674521155976508391444) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 9002983967960930648086) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 1135043456478969976) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 12214452278) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 936838891574001700) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3539325) (lf 7674674288259443916838) (lf 14161207443)) (node (lf 100617327796375) (lf 1135006070465789982) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 138552693194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 7969633027961332547596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 7674737355146901635140) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 105558351282216) (lf 4362575901) (lf 4362575901)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 8121147497) (lf 9002686725987477143566) (lf 8121147497) (lf 8121147497))) (node (node (lf 1417261) (lf 1008911876090257472) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 7527091332868290822190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353181) (lf 1098986071620747332) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 7231862349700968775702) (lf 1138823)) (node (lf 130303739076749) (lf 954875282128011340) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 8265096203806836424750) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 792710509358350348) (lf 15101272273) (lf 15101272273))) (node (node (lf 5167620109) (lf 3424597) (lf 8707655926492527198244) (lf 5167620109)) (node (lf 64325255864341) (lf 783712102304301084) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 123158187999296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 1044931879700856880) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 954852741669879836) (lf 9002839867066505691184) (lf 7822230220957683957892)) (node (lf 66524279136297) (lf 116553870327838) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311307415701) (lf 108862054137926) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 7674584201973245181964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274378863047984037892) (lf 963865983540813870) (lf 9076770976141740277840) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 639016) (lf 4362592303) (lf 4362592303)) (node (lf 136903762026697) (lf 792723704772952100) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775456441) (lf 7305703364793423233038) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 8560081966206000955414) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 138549404860494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013063) (lf 9150449850652492824628) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 1062927586512699406) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3408225) (lf 7674737337554715590692) (lf 1171471)) (node (lf 134702591025301) (lf 9298113862040845713436) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929432590) (lf 9150593976835685220424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425608) (lf 1062957273326649412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3825393685) (lf 109962102112286) (lf 9002983982254581809200) (lf 3825393685)) (node (lf 1116998273120780468) (lf 16912449566) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150688575524852891828) (lf 8707691942095406694412) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88859811120685952352403462) (lf 1116991671687995444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 9150368781461153497132) (lf 12953575601) (lf 12953575601)) (node (lf 1810587) (lf 972868789379727398) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 8560226076996030562318) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 7674737329858134196246) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 1117010363385823299) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 864791189248278582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 792716006916489238) (lf 7315693605) (lf 7315693605))) (node (node (lf 5436219407) (lf 3277173) (lf 9003074047650059616292) (lf 5436219407)) (node (lf 93696104730989123407855638) (lf 819750793317302302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097864) (lf 15033172046) (lf 15034097864) (lf 15034097864)) (node (lf 139104127590605) (lf 1062977064535949416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478020865789331144716) (lf 98966985670696) (lf 8707800052675719594040) (lf 10478020865789331144716)) (node (lf 1548459) (lf 1008905279020367912) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 6051198666989325418510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57728185999397) (lf 1116992774085738550) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926090784102505085681668) (lf 9150503889449974857772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369933) (lf 936849887965347896) (lf 8389369933) (lf 8389369933)) (node (lf 211114555015232) (lf 6125057704176870785044) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 109960357789828) (lf 3408201) (lf 6494001601647080685604) (lf 109960357789828)) (node (lf 11879694508) (lf 810733698323562524) (lf 11879694508) (lf 11879694508)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 1098968478159634468) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704425491) (lf 89620666892316) (lf 7305793449980110340134) (lf 5704425491)) (node (lf 135802505322663) (lf 963870381587218462) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610133) (lf 9298167937122211463254) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 6789068428839538032652) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 918828892922937388) (lf 7969930296323065118788) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 1116998268757737512) (lf 8389107765) (lf 8389107765)) (node (lf 66526963769429) (lf 1062934734143586324) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295481) (lf 7231862345302922264590) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 59926403915789) (lf 1116998271643877440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 100067235512366) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 1062958374113345606) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 8560081965106489327636) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 8560027923010472411158) (lf 1204363)) (node (lf 8707709976289488486540) (lf 13690830915) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 942181) (lf 1044912088491556876) (lf 942181) (lf 942181))) (node (node (lf 112710479093899) (lf 3408215) (lf 7231952429390097743908) (lf 112710479093899)) (node (lf 93091568007182266614972436) (lf 98966515908636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707800064226900869260) (lf 7822338331533634011208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500509225) (lf 891813890416492600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691241495) (lf 10469531676) (lf 8560172052492199690288) (lf 3691241495)) (node (lf 66524816023605) (lf 136347495546910) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 129752775065708) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 9002749775282748817420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229502117) (lf 13087653934) (lf 9076843038133824847960) (lf 125906229502117)) (node (lf 4228243487) (lf 1135023662652096552) (lf 4228243487) (lf 4228243487)) (node (lf 1117015867454570696) (lf 936838887815544859) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 8781442890692871716878) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 131403519221931) (lf 14228414548) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502125705) (lf 963869282075787316) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 747678911131074580) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3514795) (lf 9002902910864219226148) (lf 5301985295)) (node (lf 9002857885867424759972) (lf 138548935098396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 13690847308) (lf 5436465229) (lf 5436465229)) (node (lf 16040960235) (lf 1044943974328762438) (lf 16040960235) (lf 16040960235))) (node (node (lf 153935386165268) (lf 5235040286) (lf 7305793459875714990136) (lf 153935386165268)) (node (lf 516157) (lf 918828887084204072) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 1062934733606715404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440148023) (lf 7674737324360576057356) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1035927981531652258) (lf 900819985864613942) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 8264961094718503436332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 139104060407996) (lf 9002983963562884136974) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 9002902903167637831702) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1117015863829921888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 9150449851752004452406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 936831194992607254) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023082331226124) (lf 3277175) (lf 7305703377987562766374) (lf 1225023082331226124)) (node (lf 101717107957911) (lf 963865983540641822) (lf 101717107957911) (lf 101717107957911)) (node (lf 7718215763) (lf 16912449614) (lf 7718215763) (lf 7718215763)) (node (lf 1135037413930598604) (lf 1099008060578234476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537312397) (lf 112161125400616) (lf 9002983986652628320312) (lf 10537312397)) (node (lf 1564827) (lf 864791188308672552) (lf 1564827) (lf 1564827)) (node (lf 9076798001593970114710) (lf 1071941932995690510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 6051207674188580175886) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154485291) (lf 918839882200670272) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 1135001672419491884) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305037) (lf 1098979474550980664) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7305649324896429572116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597722763) (lf 3440973) (lf 7674593222366639472676) (lf 9597722763)) (node (lf 1466419) (lf 1134992876326076444) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 891803994811842598) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 9002902911963730853926) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1135007169977434142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 136354475212896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033958556) (lf 954857689941966892) (lf 8707836088069808390212) (lf 15033958556)) (node (lf 12953559221) (lf 13422362664) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 792718756635082774) (lf 6510288969) (lf 6510288969)) (node (lf 8121131065) (lf 8560027918612425900046) (lf 8121131065) (lf 8121131065))) (node (node (lf 97318390292621) (lf 918844280247222339) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321431) (lf 1071971070926241872) (lf 15101321431) (lf 15101321431)) (node (lf 3408153) (lf 9076626827968315326484) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548871) (lf 3391773) (lf 9002983966861419020308) (lf 548871)) (node (lf 103915728511141) (lf 954873083104755784) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007083520135) (lf 954858784151945262) (lf 127007083520135) (lf 127007083520135)) (node (lf 6510321745) (lf 1099008061853302892) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624500363) (lf 3457359) (lf 9076545771971115532324) (lf 13624500363)) (node (lf 16308936883) (lf 85767141785628) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 109964048269376) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 1098969577671262246) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 864776894858919964) (lf 9003056034351061729318) (lf 117108525670533)) (node (lf 35737953558581) (lf 963880277192015902) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530437) (lf 85222084378644) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 7969669056758351577100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 1116987273641484332) (lf 9002947965552190685254) (lf 417827)) (node (lf 12685058205) (lf 963882476215304232) (lf 12685058205) (lf 12685058205)) (node (lf 119311441764553) (lf 972862741730230294) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121032761) (lf 6494001589552452780046) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7969741119849947774998) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 117658683621454) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 138550143057966) (lf 57730333745221) (lf 57730333745221)) (node (lf 942115) (lf 738668413341433870) (lf 942115) (lf 942115))) (node (node (lf 112711552966797) (lf 3359067) (lf 8707691955289546227748) (lf 112711552966797)) (node (lf 134702322573477) (lf 7527172387765978988572) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523106831) (lf 1135017065582280776) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282196222757367775272) (lf 1071957875511640120) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 118209782145159) (lf 94568939094046) (lf 9076689893756261417008) (lf 118209782145159)) (node (lf 8120639529) (lf 1008923970718318622) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 698139315498287116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 7969786150348663422988) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 107214463942708) (lf 9076897090125446414440) (lf 8412526040113556504708)) (node (lf 1564855) (lf 1135030259721961512) (lf 1564855) (lf 1564855)) (node (lf 1007711) (lf 1062939682415673380) (lf 1007711) (lf 1007711)) (node (lf 9187586568371679461560) (lf 7969822180245194080270) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 9002839852772854530070) (lf 13221666949)) (node (lf 131404458762415) (lf 1117009268907638868) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 117659824472116) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 936830095480979476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597698182) (lf 3228009) (lf 9076734923155465437220) (lf 9597698182)) (node (lf 1499191) (lf 117653515862046) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 123158993305676) (lf 5436448841) (lf 5436448841)) (node (lf 15772246187) (lf 1062963870396416080) (lf 15772246187) (lf 15772246187))) (node (node (lf 153937533927444) (lf 1335326) (lf 7969885253729721565240) (lf 153937533927444)) (node (lf 516139) (lf 864786790262095912) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 747682759824424974) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538391) (lf 8707836057283482812428) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 31338833174565) (lf 963870386754863158) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 9150449846254446313516) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 972874286937866288) (lf 6510321749) (lf 6510321749)) (node (lf 16510599358) (lf 6493929535256949604372) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 9076734915458884042774) (lf 11208417415)) (node (lf 4362477615) (lf 16912769148) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 954863182198456374) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 747687707224096804) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3219847) (lf 9002803832771928522790) (lf 12013707411)) (node (lf 101717107859607) (lf 954862082686615582) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6789041407241773760524) (lf 1957999) (lf 1957999))) (node (node (lf 103914386137229) (lf 136350381572136) (lf 9003074058645175894072) (lf 103914386137229)) (node (lf 1548349) (lf 12214255656) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 792718756500865044) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 7969669057857863204878) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15772016811) (lf 963875884313002048) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 136350985551916) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 1044942876092203076) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 9002749779680795328532) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 6125057705276382412822) (lf 1204357)) (node (lf 130304812916909) (lf 13423370312) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 1116988373153202222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321425) (lf 675616919046504460) (lf 15101321425) (lf 15101321425))) (node (node (lf 24740957888523) (lf 3244369) (lf 7674638258362913259556) (lf 24740957888523)) (node (lf 1482805) (lf 7379472334386467536924) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 12885540928) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 891809492369981488) (lf 16577847527) (lf 16577847527))) (node (node (lf 954848892909928580) (lf 918841536836894748) (lf 7674674293757002055728) (lf 954848892909928580)) (node (lf 35737953558569) (lf 13690830878) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319253) (lf 96767426232368) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434528969722038816768052) (lf 6789140486433576091660) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1466531) (lf 918841538044854318) (lf 8560262142076933308496) (lf 1466531)) (node (lf 16980091037) (lf 116553870327848) (lf 16980091037) (lf 16980091037)) (node (lf 136903762043081) (lf 1098963531296833558) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554777) (lf 9002758783581515202574) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 7305703369191469744150) (lf 4630618117)) (node (lf 25841409253391) (lf 639043) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125765) (lf 100067638165556) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 936826796946096142) (lf 1990885) (lf 1990885))) (node (node (lf 918828892453707914) (lf 3539291) (lf 7969876235535350530084) (lf 918828892453707914)) (node (lf 134702859493557) (lf 9298077833243826683932) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465414) (lf 117661166649416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117020816129425608) (lf 936856483760046148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 963870385950048390) (lf 100060054863902) (lf 9002947953457562779696) (lf 963870385950048390)) (node (lf 136902151184565) (lf 1117015860944044062) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426915254343) (lf 792718755963994124) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513108) (lf 7674674273965792755724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120685952419553314) (lf 12080930868) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11806208975238779568176) (lf 7084333445201925619756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827037) (lf 882796796832153638) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 7674737325460087685134) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 7969876227838769135638) (lf 2617368583)) (node (lf 105015105872015) (lf 14362632278) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013001) (lf 138550545711156) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1098959682066612244) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667109314694) (lf 3285391) (lf 9076770951952484466724) (lf 95667109314694)) (node (lf 65424767508503) (lf 918828887084204062) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 14227767374) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 1062968268442927192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 138549404860446) (lf 9076689898154307928120) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 819754091852234792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804653068487) (lf 828747553117241358) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 9003074034455920082956) (lf 16712130743) (lf 16712130743))) (node (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1098975076504469552) (lf 6241820749) (lf 6241820749)) (node (lf 8389599297) (lf 7969669061156398088212) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 9195012228) (lf 3260743) (lf 8707908120375079010326) (lf 9195012228)) (node (lf 4362477609) (lf 1135043453861691459) (lf 4362477609) (lf 4362477609)) (node (lf 44535388921925) (lf 1116992771199713334) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 972867688593031204) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161436819) (lf 3383707) (lf 7969822193439333613606) (lf 14161436819)) (node (lf 135801968418983) (lf 864791188308672542) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 9298276022413756923988) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 5534689831825006821388) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10551960965571011592206) (lf 878297596391964716) (lf 7969885260326791331908) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 954868679756480552) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 936833944576983060) (lf 5973401673) (lf 5973401673)) (node (lf 8121147481) (lf 6125057700878335901710) (lf 8121147481) (lf 8121147481))) (node (node (lf 26941055082509) (lf 12886237248) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 819750794927980590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 936857584546742342) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 6789194534027151147028) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 7305649325995941199894) (lf 1204359)) (node (lf 6936768500368374268044) (lf 954875276826345539) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 116559910174766) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 828739306377379852) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167751181) (lf 3473749) (lf 8781442902787499622436) (lf 5167751181)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 136352327729216) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 1062946278210371632) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248516) (lf 954848888547205148) (lf 9076626843361478115376) (lf 954862087519248516)) (node (lf 8120639543) (lf 117653516173342) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 114359612276816) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 9003074071839315427408) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 1008922871206674472) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930377) (lf 828752501791981604) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775325369) (lf 7674638246268285353998) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9002803823975835500566) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 138546787237955) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 109963242962996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 1098956383531728910) (lf 1990887) (lf 1990887))) (node (node (lf 3154239499) (lf 3440993) (lf 7969885242734605287460) (lf 3154239499)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644899552838074382) (lf 136352864600136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355080093896) (lf 1098986070345678916) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5972877333) (lf 109955995164702) (lf 9076770958549554233392) (lf 5972877333)) (node (lf 136351858475188) (lf 1135043453861691422) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511432038939215151174) (lf 936833944040112140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298262528114529304756) (lf 9002839847275296391180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 1135006073083625524) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 7527082324569524437036) (lf 12953559225) (lf 12953559225)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 139104597410012) (lf 8707800029585975410702) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 7969885235038023893014) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 1135024764781297750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 7822284278442500816950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 828744803935518742) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219405) (lf 3162487) (lf 9076861023945032040484) (lf 5436219405)) (node (lf 93696104703966975552176150) (lf 864786790262095902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734856) (lf 1117015860944044110) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 1099005861554978920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164980977407000588) (lf 105564055535656) (lf 9002947957855609290808) (lf 10478164980977407000588)) (node (lf 1548443) (lf 12080021544) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571222) (lf 972862741193359374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 6493920524759159963662) (lf 16577880279) (lf 16577880279))) (node (node (lf 57728186064937) (lf 1116992771199623222) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 972878684984377400) (lf 6241755165) (lf 6241755165)) (node (lf 211114286383168) (lf 6493992585651732906004) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 13422895238) (lf 3457353) (lf 6789149506826970382372) (lf 13422895238)) (node (lf 105564995961004) (lf 819740897712521244) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 8265105215404137693238) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986815079) (lf 1107975677414391844) (lf 7986815079) (lf 7986815079))) (node (node (lf 3557007381) (lf 85766403506204) (lf 8560172046994641551398) (lf 3557007381)) (node (lf 135801968320663) (lf 1008906378532012062) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 136353804124246) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 7231790286609372577804) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075613) (lf 918841537910636588) (lf 8560226106682844512324) (lf 15101075613)) (node (lf 4094009373) (lf 1135012667535654952) (lf 4094009373) (lf 4094009373)) (node (lf 6510288981) (lf 1098963531162615828) (lf 6510288981) (lf 6510288981)) (node (lf 66528440164409) (lf 7305649321597894688782) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 90673421238059478307651596) (lf 1116999922857476160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834058006599) (lf 9150404811357684154414) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 1071965573368102982) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 8707655917696434176020) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 8707601875600417259542) (lf 1335435)) (node (lf 8707709974640019669132) (lf 13691805772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 827459) (lf 1062926487001071628) (lf 827459) (lf 827459))) (node (node (lf 112711552835723) (lf 3424599) (lf 7305739405685070168100) (lf 112711552835723)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196222757368004680) (lf 936849886690279480) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5838725143) (lf 13087506460) (lf 8707746005082144538672) (lf 5838725143)) (node (lf 3825639465) (lf 138546787237918) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 130852286693486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 9076536751577721241612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810742502000967812) (lf 1135014320159031342) (lf 9003074076237361938520) (lf 810742502000967812)) (node (lf 12953575607) (lf 1008923970718318632) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867454554312) (lf 936838892849070116) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136904835801273) (lf 9076590795872761413646) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 7674674279463350894614) (lf 10000375941)) (node (lf 105015240155303) (lf 14227767363) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 12080234548) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 792714907404861460) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3539297) (lf 9076689887159191650340) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 95660598951966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 1117004865827618892) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 1062958372838277190) (lf 15906726091) (lf 15906726091))) (node (node (lf 153937533648916) (lf 116559171977246) (lf 7674728341350577111096) (lf 153937533648916)) (node (lf 499763) (lf 954857684640038952) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 1098963530625744908) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798705064518622167126) (lf 8560181039900245147660) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1035923583015338118) (lf 918834384642531382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 100067101294636) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 828759098861748272) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 9003056021156922195982) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7969930271034297679894) (lf 13355786375)) (node (lf 1450033) (lf 1135030262339436640) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 7896107283534492270646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 972859992011636758) (lf 16443580645) (lf 16443580645))) (node (node (lf 149538950479886) (lf 3309943) (lf 7674638259462424887334) (lf 149538950479886)) (node (lf 135802102669491) (lf 1008901980485435422) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 1108015259832991852) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12684861589) (lf 10939383848) (lf 9076770962947600744504) (lf 12684861589)) (node (lf 1466539) (lf 918834384642424872) (lf 1466539) (lf 1466539)) (node (lf 1777753) (lf 1107970730014720014) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 6124994650483552600078) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745468587) (lf 105564055650368) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 116559775957036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980386013) (lf 1107986673805738040) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3457357) (lf 7969741127546529169444) (lf 11476770955)) (node (lf 3691421747) (lf 774704900767809564) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 9150593966940080570422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 936839991085629478) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 7969930279830390702118) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 918839882200645662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 138553498501216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 6051207673089068548108) (lf 16309182643) (lf 16309182643))) (node (node (lf 1835200) (lf 963864884029186092) (lf 9002983993249698086980) (lf 1835200)) (node (lf 12953559213) (lf 1117002666804314152) (lf 12953559213) (lf 12953559213)) (node (lf 8120967257) (lf 828747553654112278) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077785) (lf 8707601871202370748430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 130304007577771) (lf 918844288233209928) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 7822320302841473335342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843423) (lf 1044953871208480856) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 7674728321559367811092) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 8707908119275567382548) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 954873077803057219) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023044231) (lf 963865983540903982) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510288977) (lf 1108015261108060268) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 6789194542823244169252) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 954848888546983964) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 918839882334961728) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 1107976776926019622) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 900809546141335580) (lf 9076861025044543668262) (lf 117110136348821)) (node (lf 31339772813353) (lf 13422362654) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771155) (lf 85222218596374) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 8559964867118130970636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 810743601377476654) (lf 9076734941847163109446) (lf 1351843)) (node (lf 16980091061) (lf 1008918473160097832) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043093) (lf 1044920335768289302) (lf 136903762043093) (lf 136903762043093)) (node (lf 8120901689) (lf 6789149494732342476814) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8560036930209727168534) (lf 1089541)) (node (lf 26941189316623) (lf 117653516173379) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333810761) (lf 9298276001523035996206) (lf 57730333810761) (lf 57730333810761)) (node (lf 106994141370981130044981282) (lf 747675612596191246) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774704907278172292) (lf 3391835) (lf 9002839860469435924516) (lf 774704907278172292)) (node (lf 134702322573461) (lf 900805692616146972) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028331806735) (lf 8265096218100487585864) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282196222757233557544) (lf 1098979473275912248) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 100065692762246) (lf 107213926793246) (lf 7969930285327948841008) (lf 100065692762246)) (node (lf 106115288719541) (lf 14362001438) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 8560081960708442816524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 954862087988478004) (lf 9076870070726705397868) (lf 1368103)) (node (lf 1564847) (lf 16643981352) (lf 1564847) (lf 1564847)) (node (lf 680011) (lf 1071946881670430756) (lf 680011) (lf 680011)) (node (lf 1121531562716496056) (lf 8560117990604973473806) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 9076626829067826954262) (lf 13221798021)) (node (lf 131403519221903) (lf 1135023665269669972) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 123157382692916) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 972858892500008980) (lf 1876069) (lf 1876069))) (node (node (lf 95667109314694) (lf 3309929) (lf 8560262117887677497380) (lf 95667109314694)) (node (lf 31339772796967) (lf 123151745089566) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 9150593979034708475980) (lf 6510223437) (lf 6510223437)) (node (lf 1071986469458493610) (lf 1098992667415445584) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 237595) (lf 548894) (lf 8560181064089500958776) (lf 237595)) (node (lf 1007679) (lf 95662746484776) (lf 1007679) (lf 1007679)) (node (lf 135804250415255) (lf 792711602964226062) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538359) (lf 9002983962463372509196) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 1044931880975925296) (lf 6510321741) (lf 6510321741)) (node (lf 15973728446) (lf 6789077440436839301140) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 8560262110191096102934) (lf 13355901063)) (node (lf 35737416605737) (lf 16912449603) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772246155) (lf 963870381587415094) (lf 15772246155) (lf 15772246155)) (node (lf 15906676901) (lf 792723703497883684) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3416479) (lf 9076590809066900946982) (lf 14161191059)) (node (lf 135802102669479) (lf 12080021534) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 9298167936022699835476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503516619794991923246) (lf 7305550241306580729868) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 121506572181645) (lf 138549404860456) (lf 9076861034940148318264) (lf 121506572181645)) (node (lf 4362575925) (lf 1116992771199516712) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 828747553519894548) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393817) (lf 8559964868217642598414) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 138550008840236) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 1062957274601717828) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 6494001592850987663380) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 6493992586751244533782) (lf 1335429)) (node (lf 130304007577741) (lf 1135017065582231619) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 1135002771931119662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 738667313829806092) (lf 15101305049) (lf 15101305049))) (node (node (lf 1946263557) (lf 3375445) (lf 7969786163542802956324) (lf 1946263557)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 116561118134336) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 936845488643768368) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248530) (lf 89620667285532) (lf 7969822198936891752496) (lf 954862087519248530)) (node (lf 4362543159) (lf 1117004865827602462) (lf 4362543159) (lf 4362543159)) (node (lf 134705007239381) (lf 101165472743480) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028083) (lf 7231862344203410636812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29140078370853) (lf 95662746656814) (lf 8707836094666878156880) (lf 29140078370853)) (node (lf 1564735) (lf 117653516173352) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 1107970730551590934) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775554745) (lf 6789194530728616263694) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 7674638250666331865110) (lf 2483200005)) (node (lf 61026049777679) (lf 1597518) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 9150404814656219037748) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 972855593965125646) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8560172045895129923620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 10469621788) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 9150548940839411433544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136355080093924) (lf 972885280779075652) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 117659959222406) (lf 105564055535646) (lf 8560262124484747264048) (lf 117659959222406)) (node (lf 105565532897460) (lf 1135030259721961502) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 828747552983023628) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 7969822179145682452492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811084653856798556166) (lf 12080144436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 8264925065921484406828) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810643) (lf 891803996086911014) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 7969885230639977381902) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 8560172038198548529174) (lf 4764852231)) (node (lf 131403384938639) (lf 14362001475) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 7379562420672666271798) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 738672811387944982) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457229) (lf 3482023) (lf 8707908128071660404772) (lf 3288457229)) (node (lf 65424633159703) (lf 11543085086) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027423944) (lf 14362001486) (lf 14027423944) (lf 14027423944)) (node (lf 139104127639725) (lf 1098997065461956696) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 138546787147806) (lf 7969930289725995352120) (lf 1269899)) (node (lf 1564861) (lf 864790088797028392) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440087) (lf 9076861010750892507148) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 31339370061861) (lf 12215148598) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1107982275759226928) (lf 8389369941) (lf 8389369941)) (node (lf 8389402689) (lf 8707538824106122330132) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 109960357789828) (lf 3293511) (lf 9003056025554968707094) (lf 109960357789828)) (node (lf 106114751783085) (lf 85764591566876) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921869) (lf 1135007169977630774) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074085041038983332) (lf 1044925282631090212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3244417) (lf 8560118003799113007142) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 900819985864507422) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610181) (lf 123159664394326) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 6051198665889813790732) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 8560181070686570725444) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 1008911876090232872) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 972862741596012564) (lf 8120901719) (lf 8120901719)) (node (lf 8121147449) (lf 6493992582353198022670) (lf 8121147449) (lf 8121147449))) (node (node (lf 59926672416805) (lf 12885450816) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 7896026214343152943150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338135) (lf 972886381565771846) (lf 6510338135) (lf 6510338135)) (node (lf 3375377) (lf 7305703368091958116372) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 7674584207470803320854) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1008918479804039244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 9150539919346505515054) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 936825697434468364) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3539285) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 95667980976156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 138551351017536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 1098975075229401136) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 963859940924637212) (lf 7305793455477668479024) (lf 1237015)) (node (lf 35737953542185) (lf 123151745400862) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206597) (lf 118757658787928) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 8560027917512914272268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88255274414894044026257412) (lf 11678277678) (lf 9076861048134287851600) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 14227767336) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570708) (lf 882795697320525860) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238745) (lf 7969786151448175050766) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 9076590800270807924758) (lf 10000343173)) (node (lf 97318524510375) (lf 963886879429279828) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 112162266251316) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 675621317093015572) (lf 1892547) (lf 1892547))) (node (node (lf 3154370575) (lf 3473761) (lf 8560181053094384680996) (lf 3154370575)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 136355080077512) (lf 936857583271673926) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5973155863) (lf 109964249595934) (lf 8707908134668730171440) (lf 5973155863)) (node (lf 136352328261814) (lf 783720896249823272) (lf 136352328261814) (lf 136352328261814)) (node (lf 103366625961301253300994070) (lf 972862741059141644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298276040562678857908) (lf 7674728317161321299980) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 127005875364007) (lf 864791194952532022) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559217) (lf 7822230229749414133804) (lf 12953559217) (lf 12953559217)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 139104597409980) (lf 9076734911060837531662) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 8560181045397803286550) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 1135024762163740739) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 8265006136212335362102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 882787999464062998) (lf 7852564517) (lf 7852564517))) (node (node (lf 149536802717708) (lf 3211639) (lf 6789194543922755797030) (lf 149536802717708)) (node (lf 93696104730989123407757334) (lf 95662746484766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1135030259721961550) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 1108013060809736296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606868) (lf 109962102112296) (lf 8560262128882793775160) (lf 10478164998020038606868)) (node (lf 1564851) (lf 1116991671687872552) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 1044920335231418382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880247) (lf 6789068429939049660430) (lf 16577880247) (lf 16577880247))) (node (node (lf 10920940896786848227364) (lf 1135007172595253302) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 97926681115941660810297348) (lf 11543363628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369885) (lf 1044936279022436408) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 6789140490831622602772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13422895236) (lf 3375437) (lf 7231871364596804927524) (lf 13422895236)) (node (lf 12886352046) (lf 918820090991067164) (lf 12886352046) (lf 12886352046)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 792724803009511462) (lf 7047274567) (lf 7047274567))) (node (node (lf 5704491029) (lf 89620666974236) (lf 7969885243834116915238) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 12214255646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 138552827412566) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 7674512144379207122956) (lf 16443662515) (lf 16443662515))) (node (node (lf 1573020) (lf 94568939372588) (lf 8707800059272789360708) (lf 1573020)) (node (lf 8389107757) (lf 954873077803057192) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 738675561106538518) (lf 5973385289) (lf 5973385289)) (node (lf 8121131113) (lf 7674584203072756809742) (lf 8121131113) (lf 8121131113))) (node (node (lf 90673421238057828838834188) (lf 1135012670153392192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768226848834) (lf 864786791201767470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6376054815) (lf 1044949473161969744) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 9002803822876323872788) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 9076536757075279380502) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1117004865827602499) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 9150593962542034059310) (lf 57730333745223) (lf 57730333745223)) (node (lf 942183) (lf 1098955284020101132) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3539287) (lf 7674674287159932289060) (lf 95118293049477)) (node (lf 101716973740181) (lf 100066027552796) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 9298077857433082495048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196222757368004648) (lf 972878683709308984) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5838921751) (lf 1116978477548462108) (lf 7674737344151785357360) (lf 5838921751)) (node (lf 8120639541) (lf 14227767326) (lf 8120639541) (lf 8120639541)) (node (lf 8117540287063797563540) (lf 134150821576820) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 6494001588452941152268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026919682631049378) (lf 819754099167117364) (lf 9076861052532334362712) (lf 1026919682631049378)) (node (lf 12953575599) (lf 14362001448) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 936838890701586468) (lf 778333) (lf 778333)) (node (lf 1121531563521933528) (lf 7231952417295469838350) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 7969822184643240591382) (lf 11074117765)) (node (lf 97318524477583) (lf 14228676692) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013061) (lf 1135006070466002996) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 828743704423890964) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750407) (lf 3162467) (lf 7969930278730879074340) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 105557411561502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465225) (lf 1135019264605536332) (lf 5436465225) (lf 5436465225)) (node (lf 15906726059) (lf 1098987169857306694) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056277933637652) (lf 117658683621406) (lf 7969876246530466807864) (lf 1261056277933637652)) (node (lf 499755) (lf 963864884028997672) (lf 499755) (lf 499755)) (node (lf 119311441748119) (lf 698139315632504846) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798705064518622167094) (lf 7969930265536739541004) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1035927981061849222) (lf 100060793167926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131)) (node (lf 16577847519) (lf 9076842997451894620174) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8560226081394077073430) (lf 10134610055)) (node (lf 35737416622125) (lf 16644333688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 109963377180726) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1044917586049695766) (lf 15638241477) (lf 15638241477))) (node (node (lf 149538950479884) (lf 3342711) (lf 7969786164642314584102) (lf 149538950479884)) (node (lf 105015777091751) (lf 11677319198) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 117661971955796) (lf 16309199059) (lf 16309199059)) (node (lf 1067481769849749676) (lf 5534662810227242549260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832345237) (lf 123158389325864) (lf 8707908139066776682552) (lf 14832345237)) (node (lf 1466523) (lf 100060793061416) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 698140415546802196) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 6493929531958414721038) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11611234443) (lf 105558351306816) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 117659287601196) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624254603) (lf 3539277) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 810733698323644444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082885) (lf 9298167919530025418806) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 972868788104658982) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 810737553593761820) (lf 8560226090190170095654) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 105558351282206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 138555109113976) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1108019665060905138) (lf 6493929530858903093260) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 15033958556) (lf 11544059948) (lf 9076861041537218084932) (lf 15033958556)) (node (lf 12953559197) (lf 1135017065582231592) (lf 12953559197) (lf 12953559197)) (node (lf 8120901705) (lf 882790749182656534) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 8781388847497343172622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95119232770189) (lf 109962102161480) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768159698950) (lf 109962840309806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827031) (lf 1062968269717995608) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 7969876226739257507860) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 9076861015148939018260) (lf 1106053)) (node (lf 130304007577765) (lf 13423108168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789314) (lf 1008901980485697582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 12986944728738600517712) (lf 639588122027474956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3178833) (lf 7231916400593078714404) (lf 1155085)) (node (lf 16308953267) (lf 10469310492) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 112163071557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 828759097586679856) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 900805692213452828) (lf 7231952435987167510576) (lf 117110136283269)) (node (lf 3825655861) (lf 112155421147166) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 90170356465700) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 6125057699778824273932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 864786796906020910) (lf 8560262136579375169606) (lf 1368227)) (node (lf 12684992669) (lf 13690830888) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509769) (lf 1062934734277804054) (lf 123709622509769) (lf 123709622509769)) (node (lf 66527500640313) (lf 7674593210272011567118) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 6789194535126662774806) (lf 1409392645)) (node (lf 61026184060967) (lf 123151745400899) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101460473106039095364) (lf 7084369478396991160372) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892581) (lf 792711608869978126) (lf 1892581) (lf 1892581))) (node (node (lf 918820095354028164) (lf 3440987) (lf 7305793448880598712356) (lf 918820095354028164)) (node (lf 103916265447589) (lf 109961632350236) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232104501263) (lf 116561655005256) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835915977) (lf 1107986672530669624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117657878806662) (lf 98966985670686) (lf 8560226095687728234544) (lf 117657878806662)) (node (lf 136901614297269) (lf 1117010363385823262) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 7231952416195958210572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724216359) (lf 954870335466537012) (lf 9076897092324469669996) (lf 30239724216359)) (node (lf 1581121) (lf 16912449576) (lf 1581121) (lf 1581121)) (node (lf 1007699) (lf 792724804284579878) (lf 1007699) (lf 1007699)) (node (lf 1121530463204868280) (lf 9002839848374808018958) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1105927) (lf 3424567) (lf 7305793441184017317910) (lf 1105927)) (node (lf 131403384971431) (lf 1135023662652096579) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 9150593965840568942644) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1044916486538067988) (lf 7315726437) (lf 7315726437))) (node (node (lf 11678113930) (lf 3342697) (lf 8707836070477622345764) (lf 11678113930)) (node (lf 31339772698647) (lf 327710) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 136353133035596) (lf 6510223433) (lf 6510223433)) (node (lf 1941613) (lf 1107999866670202960) (lf 1941613) (lf 1941613))) (node (node (lf 253979) (lf 1597470) (lf 8707755016679445807160) (lf 253979)) (node (lf 417835) (lf 1008901980485435432) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 792718756098211854) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 8707908114877520871436) (lf 16712130791) (lf 16712130791))) (node (node (lf 31339370061863) (lf 963877534855512118) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 7822320301741961707564) (lf 1663171) (lf 1663171)) (node (lf 8389402717) (lf 1062946279485440048) (lf 8389402717) (lf 8389402717)) (node (lf 135255903944894) (lf 7231799298206673846292) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8707836062781040951318) (lf 13356032135)) (node (lf 3288703017) (lf 16913031292) (lf 3288703017) (lf 3288703017)) (node (lf 1053954476615417994) (lf 1008906378532208694) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547845) (lf 828752500516913188) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3473789) (lf 7305739406784581795878) (lf 12013723795)) (node (lf 135802102669463) (lf 1116991671687872542) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 136353669906516) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 7674485122781442850828) (lf 16040943791) (lf 16040943791))) (node (node (lf 8117414155484147122316) (lf 138546787147816) (lf 9076897063737167347768) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 918839882200645672) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 882790749048438804) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 8707538820807587446798) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 98967723868206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 1071964473856475204) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 6789149498030877360148) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 6789140491931134230550) (lf 1597573)) (node (lf 103915460010125) (lf 112155421147203) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 7896161322331974303790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101305041) (lf 747674513084563468) (lf 15101305041) (lf 15101305041))) (node (node (lf 3020136461) (lf 3391829) (lf 8560081973902582349860) (lf 3020136461)) (node (lf 64325255864357) (lf 94568469331996) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 117660629778496) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 972874285662797872) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 85767142006812) (lf 8560118009296671146032) (lf 954862087049461892)) (node (lf 3825655849) (lf 1135019264605519902) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 107762542510148) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641320661) (lf 7305649320498383061004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414894044227608610) (lf 107214061289518) (lf 9002983999846767853648) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 123151745400872) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 747687708499165220) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456473) (lf 7231916388498450808846) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 7969786155846221561878) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 136347495546947) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 105565196386356) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 1044913188003184654) (lf 1876131) (lf 1876131))) (node (node (lf 918828892453707908) (lf 3375457) (lf 8707745998485074772004) (lf 918828892453707908)) (node (lf 134702591025317) (lf 116558702215196) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 123158724870216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541542600) (lf 1044942874817134660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870385950048390) (lf 105557613084702) (lf 8707836077074692112432) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 16643981342) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426915254295) (lf 882790748511567884) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618382004) (lf 8560117989505461846028) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88859811120682653817520134) (lf 1116991674574110772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 95669054717996) (lf 12953575609) (lf 12953575609)) (node (lf 1810635) (lf 936839992360697894) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 7969930266636251168782) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 8707745990788493377558) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 14362894422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 7527136373262611120182) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 747680010642702358) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435940877) (lf 3178869) (lf 9003056033251550101540) (lf 5435940877)) (node (lf 93694038668630720082395158) (lf 1116987273641295902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034097868) (lf 1117010363385823310) (lf 15034097868) (lf 15034097868)) (node (lf 130307900154029) (lf 1108004264716714072) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 94568939094056) (lf 8560226100085774745656) (lf 1286173)) (node (lf 1548467) (lf 954862082686615592) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571270) (lf 891797947900542990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 5534689832924518449166) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 57727649128485) (lf 12214362166) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 112161729380396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241820701) (lf 882806692436803640) (lf 6241820701) (lf 6241820701)) (node (lf 8120967233) (lf 9002686729286012026900) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 109960357789828) (lf 3342663) (lf 9076861016248450646038) (lf 109960357789828)) (node (lf 105564995961004) (lf 774704900767727644) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 1062939681140604964) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 109962102112323) (lf 9002839861568947552294) (lf 1220629)) (node (lf 105015642742935) (lf 100060793061406) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 6493920523659648335884) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 900814494413422636) (lf 9076689904751377694788) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 12885426216) (lf 4094074909) (lf 4094074909)) (node (lf 53332287332425) (lf 1044920335634071572) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295513) (lf 6789140487533087719438) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 59926672416781) (lf 13087801408) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338127) (lf 1044943975603830854) (lf 6510338127) (lf 6510338127)) (node (lf 3408145) (lf 7969786154746709934100) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 7969732112650693017622) (lf 1597575)) (node (lf 8707655931444491223180) (lf 13691543628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 972854494453497868) (lf 876645) (lf 876645))) (node (node (lf 95118293049483) (lf 3359063) (lf 9076590807967389319204) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 918844280381472840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 882806691161735224) (lf 1908841) (lf 1908841))) (node (node (lf 2080563219) (lf 963856087936163868) (lf 7969876242132420296752) (lf 2080563219)) (node (lf 4362543157) (lf 639006) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 127553751810152) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028069) (lf 8781388846397831544844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99517413499013) (lf 11677491246) (lf 9003056061838852423768) (lf 99517413499013)) (node (lf 4228309023) (lf 1117009263874179112) (lf 4228309023) (lf 4228309023)) (node (lf 1117012018962530504) (lf 891802896575283236) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641238713) (lf 8560081961807954444302) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 7231952421693516349462) (lf 11074084997)) (node (lf 97318524510351) (lf 963886874261880899) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906183) (lf 954862082686828596) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 738671711876317204) (lf 1892515) (lf 1892515))) (node (node (lf 5301854223) (lf 3490145) (lf 8707755005684329529380) (lf 5301854223)) (node (lf 6936804533563976614036) (lf 136349911810076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 1008918473160114252) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 972886380290703430) (lf 1925227) (lf 1925227))) (node (node (lf 5973155861) (lf 10939383838) (lf 9076861030542101807152) (lf 5973155861)) (node (lf 136352328261812) (lf 864785690750451752) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038939215151126) (lf 1044920335097200652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7969876222341210996748) (lf 2023543) (lf 2023543))) (node (node (lf 819750800901554310) (lf 864791188510081078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953526449) (lf 98967589650476) (lf 12953526449) (lf 12953526449)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 139104597278908) (lf 8560262105793049591822) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 8707754997987748134934) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 15033720928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 105565330604086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 891795198718820374) (lf 6778560549) (lf 6778560549))) (node (node (lf 149538950201356) (lf 3252619) (lf 7231916401692590342182) (lf 149538950201356)) (node (lf 101717107957927) (lf 954858784151683102) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 16643981390) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1071986462813962348) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164998020038606860) (lf 109964249595944) (lf 8707836081472738623544) (lf 10478164998020038606860)) (node (lf 1564843) (lf 1135006070465789992) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 1062934733740933134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 7969660050658608447502) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400875) (lf 1135007169977540662) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 1116987273641574444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305045) (lf 1062950677531951160) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7231862348601457147924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 7305658340891777351716) (lf 1006739467)) (node (lf 12886352044) (lf 10469228572) (lf 12886352044) (lf 12886352044)) (node (lf 100344827939109294114947140) (lf 9150548930943806783542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 828753600028540966) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704687637) (lf 774708756574732316) (lf 8560181054193896308774) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 1116992771199516702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 9298276023513268551766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 7969660049559096819724) (lf 16577880275) (lf 16577880275))) (node (node (lf 1835164) (lf 107213927071788) (lf 8560262135479863541828) (lf 1835164)) (node (lf 8389107741) (lf 1008916274136809512) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 747682760361295894) (lf 8120901717) (lf 8120901717)) (node (lf 8121131097) (lf 7969732108252646506510) (lf 8121131097) (lf 8121131097))) (node (node (lf 97318390292645) (lf 1135012667535679552) (lf 97318390292645) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 105564793733166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6375989279) (lf 1062963871671484496) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 9002839851673342902292) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 6494001593950499291158) (lf 1335443)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 9298167915131978907694) (lf 48933703852101) (lf 48933703852101)) (node (lf 843843) (lf 666610819303374862) (lf 843843) (lf 843843))) (node (node (lf 112710479093893) (lf 3211609) (lf 7969822192339821985828) (lf 112710479093893)) (node (lf 134702591025331) (lf 105563585773596) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 954873077803106376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 1044936277747367992) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832447049751) (lf 1134992876326379548) (lf 7969885249331675054128) (lf 47832447049751)) (node (lf 4362543145) (lf 1117009263874179102) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406036) (lf 135250333204598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205941) (lf 6789194529629104635916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1026915284114751620) (lf 864790095440904244) (lf 9076897081329353392216) (lf 1026915284114751620)) (node (lf 1581247) (lf 15033172008) (lf 1581247) (lf 1581247)) (node (lf 761939) (lf 972867689868099620) (lf 761939) (lf 761939)) (node (lf 1121531563521933496) (lf 7305739393590442262542) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 8560117995003019984918) (lf 13221601413)) (node (lf 131403519221927) (lf 1117009266760155220) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 116560312827956) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 882786899952435220) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3178857) (lf 8560226089090658467876) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 112155286634526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 116561923440716) (lf 6510223439) (lf 6510223439)) (node (lf 16040943819) (lf 972891877848842320) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261056277933637652) (lf 117653516083230) (lf 8707746009480191049784) (lf 1261056277933637652)) (node (lf 1007677) (lf 1008900880973791272) (lf 1007677) (lf 1007677)) (node (lf 122610110881991) (lf 698140415144149006) (lf 122610110881991) (lf 122610110881991)) (node (lf 113038991888536552793096246) (lf 8560226075896518934540) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486322024707295297670) (lf 954863187500105782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 891809493645049904) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 16510730462) (lf 9076861011850404134926) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8707800033984021921814) (lf 11208351879)) (node (lf 3288719405) (lf 16643981379) (lf 3288719405) (lf 3288719405)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 1062931984559210518) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 3449251) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 105015777091735) (lf 1116988373152940062) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930401964) (lf 6051171644292049518604) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12684861581) (lf 1335336) (lf 9003056044246666379320) (lf 12684861581)) (node (lf 1400987) (lf 954863182198259752) (lf 1400987) (lf 1400987)) (node (lf 48934106603593) (lf 738675560972320788) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 6789077437138304417806) (lf 2039929) (lf 2039929))) (node (node (lf 15772000427) (lf 954868685058244672) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 123156845821996) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 936856485035114564) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 8560027921910960783380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11476787339) (lf 3359055) (lf 8707610890496253411364) (lf 11476787339)) (node (lf 12282405043) (lf 864776894657396764) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323595) (lf 136351656640566) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798631) (lf 1044926382142717990) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283283) (lf 819744752848519196) (lf 8560262118987189125158) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 12885426206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 85221547507724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 11543273516) (lf 7969930297422576746566) (lf 303139)) (node (lf 16980123837) (lf 112155421147176) (lf 16980123837) (lf 16980123837)) (node (lf 103972048137830297584173128) (lf 891797948437413910) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528305946681) (lf 9002749776382260445198) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 130303739125925) (lf 109956397858883) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 9150485876150976970798) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 1071975468972752984) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 8560172037099036901396) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p38165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a829a0c007002e199c28783eca67f1444085533da6664cee3ba90c0a67308240fc8360a66f04741fd5335a3e2219a999c0070026144c998c2b1021d4cbe3ae868b24dd4cb64568824a63f21b498f869aa65716d424a53298ed2430a993c8ad104a4c960d89323843e09d2990c20d092602a298fc8ad11894c76350919f26374a7445f531985ce430a98bc2270359155e1dd865309da0f522aac5550b66155a98ac06724154c4e26d8552a6231bc43338642a61f13bc1ea530d8cce143c9534837878620da985c03b02b24b22984c2cd25f14c1e1db8174a60b19f429883fa85fb1a4402d840c85f70bec1aa82fca607196c3ca86b0a603196c3cb86b0a51305fc94452f983024be297fc6190e754bf6005800702494bee0038126a5f319dc02781aea5ef1bc43c6875c880f0f1420352f5889e01d2979c06108150b063a4874b02510af6160834f057947be03391eea5e3150420352ef887e4bb632e86aaa5d716ac974c3a30f8504b6019806b002202a2094c12d002604a2973c74b24954b960c2803d03354b8e191831f18611cd605b80b915751cbe07081088dc31cd4315872e8dbf1b8431486dea5c3132c2ec849e91cf239c417c8cd105d4b7e33a86a0a5bb076411852db8cd6068a284c5090b7d4b66378872ca5af0b8416d83609f4f0e8417a477d8efa3e9a7dbc0e1024d3d267a48f2d1e5e1dec7994fa79f463e943bd8fa68efb3edc3c3877d1f713ede7db877f1f754b563c18fb6a5a721dc47288809e933d247a2877d1e813d263c3877f1e9106460bf802903e20642968c0e1021d4b3e03c80c0a59b47741b086f9051106fe34981bea4db0e7493652cb818a077403c821a908f237c42352c980f2029a963c14d0292029a962c4dd0df94b0e03c80c2a58306240ee8022a57f34743b28d14a57b0b240d752bb843e1baa95cc0150c854ade340919f877a0fe28b3d1670efa1dec8ad5167a2ce1e1c8cf52b59036234646588d0a56709fc1b047678ece1d948aa52b18086042a957c1870d1e190a29ec0e90a7a1392956c69f035a4aae06488be910f4a7444352a983b6093a448c8df11214a9e1e1844500720fb2952c6830d594a8e67692a1897e333294fc3bb07a50fd61de83f4a53b2384432529b8b6216f424b529982fe064294bc05700d94a5612786eaa5270eec325842107a54a462bb8b92a51f1bac0ed8360a51b07ec1b0528b8de616fa944c28d0c9a00b40c952878c96108c350528583b601fc06052838e4e1eda057c0e1021502ae0558009015d4a0626280d8a4ff177c1ec8496a4fb17f43ad87c2a4f7051c1cb811902d949e60a38399017e05ba93bc39f24eb1d043e152738e461c443215271873e17ec3e1868b06fe176c3dc86b9022549be2fd926aa4db076c1368254a4d70e7c3e252698bea051c08d816b24cf14dc932c7e3101d498e2f287b882271edc3dc86f10cc2190a086c10d0016044a930c185006e19a415781a080eb01d40038072a4bf015c039525d80860fa292dc0190026030a3edc0050fb61f6292cc6bf08cd103e032840ea4af22cc3fdc8df0ff5103e1e2854d0d22103a92ac3a50f8d494e32e83e6a4a3197c357524f8c9a0642926c18705c606f2925c3a30f81145628985948a0f141c28a85bea493061c34481baa48f0df40bb52458e7e18643505243824e0064061524182f617740ba523f850e0d8291ec5df093548ee13f82f682f3183c26785e702f148e6021810ea46f05242df523581c204aa204c3c5081148ce1da8360a4630f0c0c28045004548be26d85bea45b198c24783e69ab335642df522b90322302914c66b008a0faa913c8ad10c1206647188188813150c2188408a44b10cc911c687243148860718360903f010415a810e8fc31f8440f4085829a021211dc23b046a0d82450c8cb1141487e04080c2a43b0f14204521ba3fa115a90cc3c50815485e34692158d2a0942905c3c524150a8e15186690dea1cca901c39d0771202e901880aa42712b4908c7e51021483e0618019024948362fe87c4a4171a5420552098d2606f2903c0e7024948160708124a40723ac45752018bbe14728ffc69123fb0f1420751fb878a1a5420751f9830e1a540df51f78bb2132c24b487f91d621fa8fac6f10e5547ce2ec849691db235c47651f191c621728f7c6950379225e475889691071fcc45847e58fca220a416c8e510591f8e3f1889aa3db2184456881ca3d70dec8ed489f90ba238c44f48419082237c40251e98d42479e42e88e3118147960a680c2a3c71ae436d51e183b6094235ac577194d1ace35986270d69477e17f835b04b147760c4818b06c1476e0ed8218a3b309a45e451d788c616fa8eac3890dae1eea8e9c0090185474602e80c2917b0e3c45e51cf8fca1fc406c480390a21fce47288028fcf1f9c3f951cd852e214441fc8e5107d472e1e383c90b7d472626b8536a38f02840cb821aa38b0a6c8e051c384fe47060ed838106c146fe0a285d502a91fae3f588970a6d46f6118834705a122f613d82d0906f199c1f647e9902e03264708820818f031c00880c88faf1fa441b46258fae22f43124833919a20ca418c8eb106146ee0708022a373136c28f51b780aa030a8dac84f236723ac40548139172204a8d8c381042946be0a2808f02ae03648d6c80311ca1fba8d5c461092946a666384b719ad) (ReplayFast.packedGroup 6 0x42c4734907900b2022420884172799022683c80891cd23f6c1e9c03501e3016403540899cd241e403990b10cea0224a1690c301e221b445688c511b60f4c85e852b25fd0f4e03994350d3503c6734942d2186016403990b10cea0ef41fd93050a4e40541719414811339a402c909d02624054904909d026e42f4a1a8131202a39a402c8073216219d41de90c32862505c9d4807500d642a47888025281a149c2c383fb2866219c436830f11c622b442e87d911b60f541e9873f01e2188c0448004a86b39a403986490c96430498690a8a86701cc8588675077a39a496f88c1117e238c470885d10ca0fec29385950b32139c22290a9005e0f52a18d09d026e42f409890151cd201d42c5940ca85f1e0485e533b882e4cec854542d80b206f2a15c84d104d4e8e0e593a2a853118c24d542785ae0d829bed37d1cd201cc33a81cb0d4222fc47088212746405402b80e127094df673480730c8a192c9be5425807201aa99dd30d2675508e02a806ca8430154a0fc06b00120312a0ec0730cea231c34f52ad8302089c956541ba5561a7aa0cd31b07f54dd60398675077a1e4c3cc90c321821bbc298937526091cf6161873ca82f00e422292968e7b1bbc3248675077a00bc27a873d07a9504e02b9412a5ff4bfc34d54159cd2504e095800b00d5504634586b90c85226e1e186e7262113ae017928723ce4c3a1fcc02f077a230445f88e311c2217443283d307aa0fec1fc84f309d617cc22f85a9113614da95ec1cb0ee24af4a07d2ab0d4148260c382f324115036734940b80ae01ac0058126a487015c92151d3a3a601aa98dd31b0d3d50263c192dea80f1f6c433540585ca1e4c19a5403830e0b9434981b8837b061c0de52f18d224bc2447c8e5111d4db63c6936ca61f0eec325930e9007200c1d553f1877a4fc2a00d28b0b7e03a42724517841a09da284c5170a1149163399244a7ff060411681aca7fb0eec1ea53fb830206ba9d1c1810cee4e8a9c0c6bd27014fe61c28360a693060498c822d26914fde3459362837f018c0c382f3037d491646388dd24894fd63c086a2a7e71e0403951ef830e47ba9f8c52d07f54c5e0c0931691bf16a444dc89b11be229a8f7c2e323dd4fbe3c18072a7db01848fe53eb8c9619c434f5351a6a2223a9b6c6f10cce4db20dec69303794fa635d85bea7cf08041b053e580ce47ea9f1c7ad19f94f8602d93baa713152c9c453df878a01942a6840c88170f14734805b08154f7634186aea7b74ec435753d9874e05d2039ce6900e64f5e2088074a7ab194c27a870aa7a701d473448c991ae23229e8c5ff279f0e9c0bd50bf8cba42fa9c2c05327094f36854934d807201b285fc511269921264758849069501ce03990bf00b639a29dcc3b704ed42fe0398047217e42c41de93b91cd2015c02c901520f21a049e793cd25ea42f429683fb10da22b4412932583020edc19a82c326494f3e340875f0f361e443cb90bd2186430429693470dde4dd61669374a79b016483c80551eea422c112804700ae40543408181077a001c00892f5217a14b41fd886710da238c456885d104a06c416182cd0666430c34292ed215204cc7ed82b12182155c276865300560f3c788846927354df69be92a721514f2e11c8360a79318c435653c783020b0c9cc83250362087c13753b99cd2427402b901525ea4ee29e2c15902160f6405353b58cb24d9298cc6790952467a3b5c6390dd51496163935480e742fc73493c31cd242fc85883bd276a4bd4039806b217a111c0058025006a42a47ed84ef278a4d4c98c907900a61a041fd886710da238c456885d11b614941ea90c10c3219143cb86ad0d0a430c3b5873aa78b39a485f806b006a3f6c97a90bd026640529e1c3c50d0e10ec20553c1830e47ba946c73f251a209a9dfc75105f54ef6289859a8a4b009401c85572151148629085ad0a494eee01a806ca77304d485e53b782664eb298cc5270a564c6409543ed87860fb29dad09d00ea113c9d9d0bd026e4eb29c2d355257a0b0c9c290c2a76318a437553af8d0a1ab29d6cfdb275700d403553a9806601aa9d3c351049d4e96019806ca5db111c97653a3858e06ba9c5c3c3007e4e2a9bac86d26ea1cfa9bec5110a264df485453878a8a4e1a9d0c2b10a261cc29cfc2e706694e76154829d06c14af60c092bca7370564053539985b60b8499c539785860cd29cac159260d4e4e0ac8174a72308f4924538f8c6a18dc011538d877a0b349829355265b4cb4436538b89260faa248c491090a16fa9c4c5470b7d4e1e1738128a70b151409552cf843e4b3a9c1c1590076029a9c0c23703f601fc0f3537f85620cca9bec65321814dee3a08642a6f31bd41b042f185d60bc41b05377885a1aba946c84d11b91ec636c86dd0f624a329bac8ad11b54dce47088d28e7b218445688db0e794dc6343842d25d94dbe02192d0a6db14641588730a6d705640855369803202b29b3c6590d594af633f92bca6cb1ae436e41bd85ca06f29b1c6b90dd54d8634186eaa6bf0e943e2534d87864d329aec7f310194d6e0f18360a6b3058c0885357830219fc16681aea69b010c9a6535583021a040d753538d1249329a8c8e51162181a9a7c18703794d3622183eca697087c065534990da4cb40d640af82b200ec0575347877a19f429583faa68b08fc92453438f02)) (q (ReplayFast.packedGroup 6 0x4d52955d2ab26a94e3684c84711e154e2e3ba8cb2a70b01f4242922ca70319d48cf53758096089433b81aca6ab192c34f53538d1a10329a6d24d265a49729a4c47125254cf63d386f10f494cc601384ef08e20f42994c681044a4bce979924ca64f198c1f55319a17a3e02988d2b70d02089497951e988e200ac32591e925254c1625184a11ef94bce437942b03594af6938908f038e41f2938c1cb03a641c2927c23f241f1a3c0dd51af8d2a10326cdc68708191ec633087b091d7472ca00489b8d16226a472c373235d238601d933c91b319dc6cd48d78cee4af2466c6792691232e02e920e90c30f0c43048bd80aa01aa45cc3c3262122de3cc93a0915b014c9c648ab877a4c12292c0530a491d9e3b1876682ff05fc92748a9a4e249ba0aac14502a905a60a3816882df051c0b747af8f521eba0c7c17f031d06560bf8194832705fc0c94157828a055a0a8c14502a1054e0a28152879f0eec1e743d187760f421ebc3bb07ad229e18188bc82e3051c0b8416d828e05b20b5c14702d506c60c081b0835306040d443fb877a0fea0d6c181035906ae0c081aa87ef0ef41fb43fd877a0ff242cc42326e9205642c88149013216440447ff90b21ffa3fac8590fe9213645c88b68fab21343ea47df909a1f7a3eec8ad0fb921b6456886c90f7233443d4873919a21ca414c8cd10511fc646687f09073239441c434b91ca0d2a43bc8e510ed20ee475883a908723ac42148a591962362445c8d71115001647080048b5322ac2d448a3914e16a2425c8a90b5120ee45185a8907322942d4434b90960d2a13ec83904f91f5641d827c800b1f5400247dd8fba00123efc7df00094b6e31c86daa56f1a0402984a3233d4a263468406a4fb013498c527980ae4ea292ec05326a949661e292f2a4a7061496d41918ca2064229ec3c90a79493602992b6a45b0f1c92c52298bee49e2904c1d1251147e61e1925c8813019420451ef878648b28eac3c324a5430e031924c81db052c07641e78312079a0ddc187037506e60c381b888cf0f1c23341678292059a0d1c185034506860c281a0833b06140ce419f830a067a0dbc187036d0fa61e183e887df0f0c1f7440d878a1032144c18b051113961e484e4833706140cd43eb87860faa1f3c3c307cd42f60319208a1631a449ef50a980c64d4a84ec1892701422e02f9390a0f30e8c93e501580ce47e27bac3c3245139a62f291d491a701340298f6a90c3122c1f544eb86b60d5c17b408986660de419a407380e642c40448e6911a6015c02688608817136c2a740739cd201cc80a8e6911a6015c27591ef213a102c21c93b289d739a4469805709d621868e98f7489d7234c83c807309d6072484581cb213a39a49e9842f215210e485e841100ae012c9d68e6911a6015c43082c325fa01aa430c0730cee06049ba8861076e4c9a275c0731cd24f4c21790a9087242f420890790cee234c02b84eb2759405680a90bd05c24ca2860c05726991b9621184ea8c2f185c372501591a601cc3c3876f0ef6427486190c10a9a1a4417392f69fb7139c99841af8cee0604a0781ae843b01640c3823d0375085e10b83510439234e73488d300b23f6c85e9015270a022280ace691fb642f44698059202a014485893858d2a10e490c4fdb9cd2234c02c93b72029234e80a907911a642f40998fdb009e02247348035261f016c03552ad88464c3a471c6912431234e734804f25591f6602d806c8c47230445f88e311c21f6446980050c461cfa205c69508154df602d9218a6eb00bc987533d82b2042499dc01901494ab6044843900e9366e0e492ac90cb016c1fcc68d24310bf6339940f26110b8621c83c50a820bf2044c08900e650bc1fc909d00e6022417093872651217635c86d885c3022403990b11cd2405442e8fdb026642f499d808900e60b849944827a66a467a170cd9b202a21747ed8131213a209c84580890ebe0edc19b833504fe0b8499b4827a02a21747ed8133217a50d4098909d011201cc734882720f250b4994485d81124fcc85e808927de39a484e803500e64cf40354827a16201cc0e48675077a5074426882726aa0474a0c43f9a7de022673480730d2e02241fc901500ae01d4410c06b0072114239ec03523850fe603990b1011242f420e8675077a39a434b852d026604d41fd8fdb213a21b401a88ad00ea01ac462845100261a6c32490c10a324cc216cc6632715022673493d71cd24dd480a83f9282e42a402b885d1fb642c4039807500d6002c04487930f32162c86190c10e7a04aa044d37507f2022484583b7202a366c19a833705be0b6499b40899cd24dd480a94350112060403990b10cea0ef40e492df117e23844108865035a0fec112852724863dd29bac3f9286a022403990b11b364dd497f81c91e22422a99bc275238209da97fc1810cea0ef496f88bf11c220844329337035d2176734803510ba40548e1c05700d521761fc885d211642c404493751b363c461db8335066e367613a8d9984ee236e1d091c290bb50d4044818100e642c433a83bd1cd2072496f88bf11c220844329355035a0fec16182250a4e04747ba901500aa48d21fcc3f908224f4a1fcc073011242740e594350ab642c433a8e691b3a36649be92bd25be3f6c45f813111c240541fc882100ae4e14854800b07ab1114036408980e6) (q (ReplayFast.packedGroup 6 0x113c22384a30d024e3406793311f8214b409994450c0a15fc2768fe30f2e333a7e0cfc1005e13bc1e8846908de04b4106901aa66351d4998538d90de50ac43391f10096015c93c91c30016009401a812b0aae0b0c0d8822d019e3bb478c8f1709de196c95283d10f2e04dc9c653319df64cc47e0543980ea104403992b710d62284223844f2156033c7868033275249e400990110a5a50e42bf945309ce4daaa1cc6052155502632d868526431e2435651e980ea191c21d844f216647a493c90132872426c1db813327263f628f4c0750c8e10ec03990a7819e3c3a323c075082201cc8f48647214e35047b58f791eee3dcca1f844511a63dc4325947326923b7c93c869b1eb222fc064929d274622ac7b78f81076e1e4c19a93c7066d4c7e1d18360a14f191c8f48075082201cc9908451214e0ef4251804d263e0604a1f92b710ce21bc06791f1285650248568f15006649e49d490190022004ca0690cd041a04b4052846902b23f7c01780df253e1f6c32980b3219e06c416182c721420edc3cc8334a81b11bc32783cf253e139c017936b1fbd5026251804d263e4adc94e88bf10de50aca1f9485290649e4a04940d076e4f1428b90aea907128c026931f256e4a7445f80cf287e4f14786531fa0fa41d433a864b263e467aa36c14f28af17fc0bb540da1324f16325869aa14f104485a9077214e19dc02593c50c96426c1db80cf1e1e49e434d9013117e032499190bb85860b3419a879321754c862088039088a41ec86290b3287e4adc94e806b117e0044a4290c726425032a04c04b278a4e8c80850b788d211bc096820d216d4e861dd804b03024e829e2c64b03961a8446088bf23e2520c9a4805727525022323d1e900ea1044039855b08a200e43238f6b1ef23dcca1f88d323863d6429683fb10de4a74a1588bf27463dbc0358013278a12e434d8cc10c920f640998f7f1ea20ac491c53c59ee614b41fd886b114201cc0998f51199e18142bf84e724720c9c632cb1302323192323c07523d2156c228841100e6191c83e90770946013433a919f253a22fca42907f019e3c1c10684930259191e03a91e90ab6114401c8073287e515c323806b0022004c02b9019019e3c5409993c51fbd191e01c807500d6004400980570c8d3f862ed87b28c8f104403980cf290e191c099946d256e14b4435929d114222fc2bf84e7290a3f84085923902b20ac478c86490d3551b678793c51fb1191e809946d256e191c98f54878c0a01ca7f0cfe126423bb2a36cefb2642406aa2bd1e900ea156c228803928ae4284035805728d9515e03a91e90ab6114401c806b00ae0044a1f841100e6515c84d92b7253a22fc0678f0b2642428ca42c6470d35515ea1f9456a8c3015c7db54578822072ca4188bf28c20b1ca2b54838096032494e93a3256e404a8f4c07300b647a47b59481a75251fe0678f06a3d301d4217805b082201cc8f48f791ee219dc32593a91dbe51f6a399348a8f71a348fe5235918247c49a493a91dbd47a603a805b087201cc8f4923528f34ea4a06c0cf1e2548d602d8073246a50349d5805b2752033c77d947582663bb2a06c05b27565032a2ac2b10a35503602d93a9009651ac33b80cf00d63bb41db800b10b204ac42d82c301924c8e99181b0a46b01d4217945500e547a68f48075085e016c21c841100e6503491a947528ef4ea4a35547580d600d4325867703963f5442c9473a3e2230434d5471841a428aa37c83b100148d685681cb213147a603a842f00b610e42088073275248d486290ab1e2619dc8f4523580b64ea40258181246a51bca3890191e2a01dc015847128e64eac7ef54738776037c277800510b60f42a38c05b0cee4a1c37288c123e24d249d58eeca8df4eaca299010a46b016c9d4804b28aa48d4a35c0cf1e2948d633b864b250e1b940d788c1058647c491a946aa8ab016c9d49454a8db04d480c546ba6923bb2a34c7852109519e2eb851ca623012c9885465888a429a955d2ab26e9518e0ac810ca8c3104422290170f0e1852a2bc04b28ad517e2ec8494a8bb11a423780a928b7083486354598f0606baa2bd3fb019222fc30a54099e1e3c1c78692b70c964a7445f9408a8ab033c78653a180ee00ac9d05445a88a3f54099909ea8a73f5c09990aa904f4284785882721314d260159348a8a322ac7c04c5b8f361aca581c65327f92bb65768b030232316a576c11d02362bb2a27c11d07f5513628883eca653404c2519328a89742340998fd2a89342342979096a88f08940d65445826204d47ee5443869a0bfaa20c65d07d550fe33b8681216950f634287910d6150ee436811b07f950e609a90b2a86f00e43ec50cb8a62432a80ed0170a564072994d00b0096404c80c900d03924ca2a1ac07d014d50ce602811f17d550c602c806ea85f16cc309541d850a03b295ed2bd214241cc0e49084a7434e849a45419805619d49a488c7a66a0fea413c02b269219d441347df80b2493a352c52d0a5e42ea351c7df118d185635286150d45505e77d852d1e25186e0c082c72746072c0d788230c361f6aa0ac0df004e01dc3ed540da13e43140e5907aa803146441b53f380b648729f7c05b1b354f7e2fd8612a7a7118c04253cd9b2e16fa8efc3a123bd4ede9fd87dd10494ece238929ea75b03440678f08a743001442d5391a3ce) (ReplayFast.packedGroup 6 0x1d43238820958714641f748d38cea192c98e47d38c621b62352c059249e4ea478b4647800a01648fd452580f6079a059c6a52025001603a841100e600140598f6b1eda191c7b988d30d02034c76f92791eb214947bb844f088a3de47b881c926aa22fc064929d289e4be2292c0b3000a3db403980d31dbe49e47ac8f6b00ea191c7b9868111a6104429683fb10d221bc476942b1e223de42928f6f1586098413581b105860b347c0868525ee18147bf87770fa52b0e9fd8119158514960e385249e2301d420880b31ed601cc00286471ee61a044698f6d01a63b7c93c8f590a5a0fec94e88bf03924fd2667c57b199d191e7b684110876016c2178f791ee219dc0e4923526a902ce002807301663c421e7c7210a3502ce03980d100ea02cc223844f0822191c03992b710ce47c40028f19211a421c80693ad026604d401993a91fa64214008801302b24e6c084810b08d20ac427390950ca60f3a059c07301a201d4208864700e64adc94e88bf10de50ac43391f10d02060402684a307e20ef4002908f1e324ca49d19085275a00cc9d480111ef6423422290870c964f143af90bb08d24e6c0538fd3005e037c9fe87db09ce02cc2ca81b102e64e5a7bdd08f07e210442ad84511ef6156ca42909109264e6ca254f7b8ede1dec84b909526da512a78cd27927593c4606890708c8f01cc002864701a24222667c56919e5191e02d93a927590fde3419366800b01d420880730c8e1d7c0028d411ed6333c7b988d30d023c447bb844f088a3de47b887831ede0edc19b83351e323d641fb8f7b272a3d44017929310b6032494e93c728a13dee3af83b7066a0b0c19b86811dbe4d2442d80c90362087c137877507023dfc15881752482059a1fbc47107ee3b7a78cc75f076e4e7c3b48f809e2301d46678f730d02104403987851ede3c442238f7123d23d6429683fb10ce47c40998f51006a4e540358edf00263f6a788c7811ef1333e21c843b00b63ddc7bc876f23fe3e021fbc46908de04b41068f7a800b01d42088073000a113c21d8447199e41dc83d9075094601347f1900b0a5a0fdc43391f1019e3c1c01993a90022004c0998fd102b24e6c08580a508d2139c10683cf0c9e41fa77dc52d2015333e03a8005088e10ec2278647082201cc66790b321560ef434092b710ce21bc8f8942b019e3c4c01993a924f20044009901728ba3bec8688fdc9df747c4025818101be00bc3ed929f0166193c0d890c7058e08349dc909e999f01d4223875f082201cc6678681256e219c43791f12856033c7eb8f191f8200d40358011002601cc95b886723e21d7c77d8159273602940858469041a139c1e7864f20364e5409a90a29df7349c77d81351e223c2a7e0c75f0d024adc43391f110de50ac0678f191fb23f0409a81331faa357c7884fd9819e4adc43391f126613c66025805724f2470c00580250256155c1618f190362196c11692a51e2d3f5e7869279202204d484c939502663f5a667c075087601cc3c2909b019e3c3c93c9395202604cc7ec40058c8e1d7c03a841100e60014251804d1fbe363c83e8675233e333c83d844520ea192c0678f070f061da485d9073210611a41db8335273204b2667d07d07e21d7c2ad876f0ef6333c228908321020edc9b6939f1fa204cc8054fdf80e61d7c03a8411256e219c8f890a1216e431422290ad019e3c5401993a90022004ca0690cd041a04b4052846902b23f7c01783d109ce16540b98276a16f104403992b710de50ac340804d0ebe4c9485b50bb90d2222c43391f1079e132427385ff0b2942de20890b7256e21bca15886723e2013425190bb2746427c2228827213200cc9d4864b00264d3494983cf005e139c9b58fd4a69b11a42379471025942ee3c1900ea16f0134251805724f2470c005803902560b0c9a681cb104e0b9c06787691e35428603a807307e2156c228803923861e0480c81352142033c0998f15272a3f7a002c073000a41dc02d9480800b01cc03a8647287250fc00290b508724312002d38d288a10e4809878321360edc85d80051fb24e5485340058cee0eec025818101be00bc9d08f0f216e4a4c42d80c9000a514e05981b0a88b42cc02d9478a87f49e40678f1308723c3aa1cc0730f0242d402d9476999f41f4667907aa82f11bc949538da71a10e4a32538da16610bc8554ccf8f0e41ca323c075082201cc323844f0876111c6678f6b1eee3dcc7b888d30d0247a47ac852d07f6219c8f881331ea200d40358013026a3dbc7ed93951dbd3f6e01584710aae0f447ed8f7ea3d31a0402b927923863b7c0058025006a11c40958f51058613bc1e8885b01924a740d8924d043e4c1434186eb26c609d413886c1076a086a667c0750c8e113c0398ccf20f63f8c80580cf1e0e04d40999073272a3f427f1d27928fd333e03a8647089e104403991e9256e219c8f89439199e033c7898033275249e40088013202e51747f190d182b2042c05284e7041a0f3c32790c69fc73f74a22802f076e4a7c13b864f28b5333e03980750822113ca1c92b710d6228443391f10d02128c223938d019e3f8c01a806b0022004ca0b81590212042c05380a509ce11a410683cf0c9e194c80d90d10a5a1c8466754179df6505c09a8f0b0c0a15fc27384ed021e0ac478c4fe380e601d420892b710ce47c443588a12872)))) (q (q (ReplayFast.packedGroup 6 0x3d36096913701a63d3283fc413262141f601b819ea0eb4c6c8cf5073a53e479c34f4f798842185c7bc8f4ca0df00a40f59298a03b0f54325864922fa4c348d3501b9122228a809c669034140460188417032648ac96f500b8b56154a803c62724313f8e1c091da9fbb197c0cf4fdb90323f66460869e9e37218c3f0819287ab4674096913707aa3f648c48fdb1fba434c78d8025007200d4019917d200e3d3420a84ef03d63e027efc4ef27f93f7601b8f1a9fb704b489b8fdb21a600dc8e14fdb839e07040e691a1220a42a48b24fd987aa015c8ce812d226e3c6c0128039006e00d4019917d21a6401c7a684ef03d63f640f58fdb244646827edc1cf08463e027ecc12d226e104421d8f81039e468278dd1c307a9083e107819a87ab3f648c4805b07aa3c6a7eccfd9233a01d4837852d1f7e0124096913708223f6c8d0867507f621bca158fdd220a0724a234fdd882241bc2968fbf00923f6c8d0867507f6219c8f880591fba4654220917d10b24eac8034fdd9f7e04b406891369fb73efc0969137089a03448ca4fd987aa3d347e8c0331179231e296841907f50f56837919d1fa23efc46383d49faf00dc03643d580aa0f527c0c657253247b49fe48c79fa23efc02a906f233a1044096913701a6465421a8f81089a4eac8c4917d2342401c028852d005619d446392ac9fa304b406691369efb4d3c0dd81a111b6067a786c66b03410f5603680350266401a10ec357043104b69eb821d1f7e3df47a68f0d025a46741d6c44b00e904b6096910500b23e048be83d5200e3df47a68027043a3efc3ef91a5075a462493e886723e213bc95693fd234219143448fc1889a1aba7c0c039088201ba7bec12d1ef744147bcc05927513d46335819e875b04b488280591e360eb421a8074875b08747868fbe825b04b48ce93d707aa401c10e8fbf075a46847a880571ef245f401784ef00ea113421d919523124adc43391f127fa0f44322865708e2434c7a680371eef08140cf4f519ea241ba7b8c05b27853d461ea9007025a04cc8ce43ad825a46741ea9007075a07148698037238604cc837461b81be01dc01383bd280e23221d6c677025a46749eb821d1f7e012c1ea90071ea2434c01b83ad22ca1e1c372917d0cd6067c1028f4d00ee009c8e1906f01be186a1d6c21d1f7e0f5480393d7025a3d4486980370cee1a5c8ce804b1c0a49848d3877b0c921b940d7917d058619ac0cf81a1040607dc14d8361075a1e7419a4f518cee4674025802d0c9a3d44904817f22ca07a49a188bf019206b410f83b704dd3d4633b881911824d0a096d3d7043a3efc1ea900700ea111421c844b089e45f48c49195234200bc95b886723e22064949934908d23d3409681e9040a434c0e2817e91a700dc0cd43d591a6462402d83d5233a10e49dd48d3806a03c4882807507aa4674222917d089e46842259195043a3efc02686750822128c8cf886723e24d247a6886f285600d49d5805720de4e8c8b29333234e234c0e290d3040a0ab40cd48d3809a1dd446943d5806a0f548e1906e87ab00d410e83d52312016c03684351ea10f5601a80f1220a1a041ea807508222324437942b10d622840358013076e14b410e8fbf00923dc499185ff00ea104401a82c3066a0cb43af82b10afe469c27384ed021645f40ac84411e1a3d327b8c3d51eb30edc0bd4f0d819e46521eac13522c9087602a8f7700aa01ac1ea910500ea104410e80550012009401b803521a6401c32b81c52342113c21d844d233a46248ca84ef27fa216c94e924d0942031412291a487ab015411e941e843b015410e8f0d22fa00e41ea4f0d843a22f403a84110872113c22591892342465433a8f58843b01548ce8f71200e08748d0908b220a3de48be802f09de22f4004803721a6195c03a8055082210ec9fe8f0d23113de601c844700dd08768ce8055043a3ddea12917c843b3dc4803821d1ee71e043724f7180aa4eaa10ec66f0cee08748824f0d9e1a216a7acc0330c2e3d327a8d1951f7e01ac01980cf1e993c6e9d48f4c9e3319dc955449f806e01aa24cc4990b5e127a787c68100a6089c25092f29e1b1a0402980c9269606b2126c24d241d3b7e80e852d2195185e9c89348825719d446088bf23e24a7494984b9233d001600280590c2e04ac8fd8f728257185c002805900ea1044039806b0016009401c8033006a3dc476f8f5108e2034c7b6924f1efa4c1433c812b1ef2113c7bb84ef07a2216c94e83f5119214ac98c8f58825719e4325934910b647c494e88c1233e1a6c0288f59217a04ac7c082e30ee23dba464c05127e11a9638686428c8f1bbc2ab873f114a217a30bc00500b201d420880730c8e113c21d8689088e06ec10f93a9019e4eb49d5806b1e1e3c3478986a51dda0094251867924fa13bc433886923e2232430b93fc904f14b48074647800a016403993a928d6209c0028059275250b4323804d00e6128c03a84110cea467c94e88bf019e01ac78d80391e1a192c78c4f158402149635e8524904f191c02680730946001402c807508223dec22293a9104e033c7868f150cea467c94e88bf0c961e0c34d4f7f84fe0ada7bdc0050c8e0fc403a8451007203c27b5c69303753c663b4869a8c8f01d43238439000a01cc02c93a9214d3c5e0f186429e230de415c48218a5e1cfa323c00500b2) (q (ReplayFast.packedGroup 6 0x25de68780371b2925d617192fc91f323e44b9c5b712e30d643e2496b92d6536c69c496b83d607bc6d1496992d208a41128db692d316f42db85b10b76350c1138d589217053406548f986a60d7c10c85bd029616c40a688f91b8e34ac4858d9103e225a424d849d0786008c0c38da70c6e18bc4a781c5214e37124b4cd9103e2052c0a6896908e611d46e08dbd0786008c31783eb0882342a485cd2b1b8e0d4c1af82190b7a052c0a485b1029a06149188023093a36f423a8973011e242a491c14b029a25c247cc96b06a60d7c10c88f90296053449181ed03de349c0c2802303de05340a581ed1a4e48c42d885bd093a34a41af835923ca093c6908975044a1b244c549759a520d7c1a983590b62093c69082250f72266a4b8c19f030a18b4011492386a60d7c10c88f912d6537c2d885bd093a47944914969829605344b8897300452496492847308de34ba492cd3308ea377a491c35f02960d640a6824f12d2249401189751246539c4b8492592ee25cc49294e7817e353423a8d20a9cb538422394e39a0e070468454e1a9c2073c0e48d8ea9c336840e08db2a9bf05340a583c3004618f431b835923ca533437554dd86be0d643759447a3ca093a4b5c35306be086447c814b029a34e46da896b004606146d181eb0382253a4b5c35306be086447c8db51a7205341e183c51bca37c4015868100a6511c6d181eb0cae070494c896b102d511e316819e92d70324a2381ad2696355a47cc5bd029616c40a6818700460f0c316849d12d634e447c819f1b4523e60a481eb11f125ae2d885bd078612744b581ed130125ae316814912d607bc47cc973012223e24b5c19f1a4d25a60a5814d12d625a401154db83da349aa6cc11b02d54a0e2f0838525053df634a80671ef9535e082832ca9ab0abc0ce54c3812a055a9e3c4b70b8a02540ab93c72985534e33186610a3553464238852a99f1afc2df54cd8312061c12754cb8b925002a64c1070e421482a63c4db0b061472a54c2b5295153161e183c70929530e2e29480a9831c4c3928642a97f099c06e54bd8c66189c39854bb8b9252d245dc7f5117552e6333917d07da027e04f8166a96f16e42da8552a96b0dcc0478156a967134424c54b188263a62a57c5e30e3252b61c587b6a957135c2b184faa56f4adc2df54838bd2520aa51c36704ba528aa54c669034511ae2d2846b09f1529e1d294a58e92095e2fe87c284a7095c1ab8252a94707640f954a18bf64d7aa4fc87b102152762ed87b8a9371a4c0dc549989c603b2a4bc37f0f7152562fe926aa92719940cf47d784621f5c25753298cc24ca436e54918dee1392a47c6f9268552364098230a91719940ce54898e961f0a422c34b108a0b3a409c8131069521e33486650f75521636485d10f5d520e1c587b8a903117c23d547f8e361edaa3cc66126c93e9e0d98fa6a8ef1ae433086d8a89f176c1c485fb07461ee43e187c50d9a513aa3ac7e5095d51c62da849aa8d7198c1f65465822a0bea0b8c3970bea047c39c817128bb0b44a2dc847101d514634781b8a89f1a2c089544d90122252a25c219288b084c33281a0a87f136c2a8543988be12baa12c05f0045507e0329204a81b484425754078d22101aa00c0f302a94fe626d851a8ed74cbc345876a8d6b1ad4659857519cd4fd644884f68a0b14142df53f1823a0b429f7d3c708f11f5e3eb8884a7af4ecc09c53c790f6201a9e2c4670b7d4ece3f987f8a747010c99346b58afa1ad29d0c6610e5a18e436c539f8082066a9cdc3290d654e663f284aca72f197c0ce539599421a6466b539180ca4872940c093016a097c0b79281271b1fc44084e799cf2014c0288e4e9cf339e40278e56a0df195c837537788764fba9b5c65d26ed059601d8111029205942df51bb80ba46ea9acc68103594d36398872b04fe4fe29a1c0e305114cce2fd87c2a66301841fc4b0389ea2c0a126c05f04994a1e33b8787250d4ca631c8730a64b18440bb53238c661daa98fc03d033d4c7632f92a4a3cf19ac8f351058082441298dc65b0f2e4a9298cc6f505114c5e01d93589efb19ac0228f7c8a672264299530d807e0fa2982c42b28994be6326906ea59f19ac02283eea56f01f491652ab83ce0d8293ec6c103cd493613f931ea46b0394272520f8c7218a439852098c9a19c47ed906ea3f7010415a9012a3d30abc0d051e7808a0fb229fc53f0a7616fa8d3c47d0b7d469603092c2a34310a443050758ce2128483a519d80f2465602f80c2a313197421f8860a2fb010ca004861807e21828b2c47b10f6212a89bc67b262d441632f90d3855a0682865c28f219543460329222a19b195c94f50cb8caa064a85dc657276542de0d6821f018d429e21f86aea147118436250838d0e1aba80ec27f05f13efe02e92c29ef701849114f798f3611243594edb8f361ab2096c12d1db53d3634a81ba87ab07dc1b0420f854e083a096c3d500ea3d347bc812d226e113c8d081c91ef53de61ea8f4d1ef2462402d843927493de67a6803307aa3de433a86812342441422794309ef30f547bc92f523413de61ea812d226e40747bc805900aa44147df9375019222fc85090829ef33d34019806d203a3d341ea812d226e10442258445232a45f48508f79117e44140648053262206b49678fbea143106c34f4f4d87aa3d34841c3ad2329) (ReplayFast.packedGroup 6 0x6f468441118056192c0a581490d421b944608d0323e220649fe855720de139c68e8d070562010408849558c96052c0a481d312aa1a8437288c123e2206467f8d03005641bc9fe85571a0e139c68e8041056a04424aac1d312aa230430a49558cee19d40e9814b029a47c440c885919fe34446848d0320de061c6838041078a008a477c6b9255d022e04581af86a605241ac83b902e906ae0e28d90811726bc4aa8dc50322052c0458127024a0b0c17182e71b4e37340d58bc5131637a490588c11a1647c454041ab8b76156c2db854f078a37343b786770a4e052c0a6938f004606146c8864d038a06bc922804b2856351c9a581aa811726bc0a5814d1af24c0c47783c30116008c0c38da691df156c95682fd829605242d885bb02165154084408b9af2013c4aa8dc50cee06444d79303271e34ac1af814b06a605341e192310046084c6c880290c9a071417e8dcd011604cc6858d63085e4db46df8dcb0ef64bfa045c04f03020524477890512de24c4045811702324eda9c7c411084610946de8dc1264b198c4fd5303a60626ba5e2c42317890bf63b782fc931707144c553039af2342c01a92ad8266358a905c6730ede1a82540c039006a36f442c8d62935f25546e28d2b1b8626bc540920b1b7e19d46858039006e36f46c8841703a207145e88dbb1b4e3704a16934912ea373442d8d79253a014429883faa417342c54089af1b8625546e28037087236440e2920b1b4d2a064aa8dc5135e37a40128dc31a5616f40a485b11a1600e401b803517a236f46c88d631b82125c9a4847110c61f840c980f3150137a6325864d1b7a01146c849af9b8626bc5e88dc2951b198c21e89fb89120faa4d7c9551b8a34ac0c8835f02960d4c0a68dc113f6008c0c281870c5e18f41098d911b4e00a43268677038a2a344d7869f118220640c98de9254e342a6f4c5110a1e358c1498dca935f06146c8862f1a760d4c1ae841108360fb46858dbf0a22143c170840d1ac60afc6e58dcd0b0a0a4c3b189ae951b16f42d892ac93f737044aa8dc51a5616f42d883c3078a36f424b842108e227ec50ac06b08a9255669585bd029616c40a68a8d12aa008c1e183c51b7a36fc6f48dc1092e11c420989fb142a370c2278d0aa6031e543564a158ab637042db85b10c26181450a4de9951a34ec0c886590d5e11346854955951a34ec0c8865906be0d4c2d881850c7a084c4aa8dc31bd2112436d92eda6061eda6f4c9551b860d4c1af8185042618f454681910cb234ac2de85b11bd24ab624b86dc9bd306146c8835302920d7485f84431ac60fb42878dcb057e0a4c47e808f12d9256638c87b692ab342c4aa93c31b7d25565468d3b032219644aa84110d5d25562ad8d0b1a5606146c88029030e369c1a9835f04262a3469d81910cb237a442d8955038636ec4ac8dbd2176155c6e08dcb089a4c024accd3b0b6216ec97684470f2e0fb49dd851e92ab16f40a485b1129e23d44aa8095088e113424b89589bd3061c6d380530d0206146c8814b01924a74464934707f635e46e68527025e0b9c1618dbb038649726e7c94f011e23d269dc14b029a4e3a546ca8d032219642de835f06a616c44b986b90d06342c01b82130dba3f0424b4bcd8d121aba47cc44306a616c424493030f6e1b7a327c7190a3d064647c81910c9e2f166de8a8d8072342a545c6910f8d193e0c88d2b1b8e23e432781f11317262c6c8464f832223e4327898b806e342a327c5b10b7a0f2c24e81911a56371c23a864f11f20d4c1af82191a1636440a48a8d004a00d46b180f30292065440e9227255a0f5a4b5ca8b01222f120c8c1911a7203348f28d56852310c41fc419191f20d4c1af82190b7a16c42dd897312d60a4469d8039006a127428e8dcf179a25dc6f0898b089a10d46f181911bb92f360f78475179a4c9406691e51a79373e2dd85b1007200d428e85bd093a25ac0f78de908ea2f349928d6d1b9e0fe46b4532582924ab607a8a8c9bd300e4266898a832319440e78675083a06426e7c5bd0b620f2c20a849d178906467ed81909a7723e44b9835306be086469d4d7381a6344a148c35306be086447c8973052234ee4b591e51a5303346804bb3829a01340618d00852325ac1488bb317a305249924bb38072262e0698dde852316c42de8039093a00d401b81ef0c9e11d44c5829101a635aa148c4750b6216f424e835306ba112c1fc8bc51ad2105c6b7868326060afc7bc82909317052499280371672262c22794e1019a034c1268d50931734a45e28039006e00d44c58149151a009459c80f301ea2ecc1eb8bcd0e42218c5e887e10d3206546d04d29807200dc01a898b0d064c0a4c5c149151a0d4c2d8835d0b760afc2918bb301f22f324b5c0250b7a16c467f8039006e00d424e8d2f12d6349c6918d291a6e1a0c4c58d3b124a35cc22793029ae7348c69785b10b7634d428e84ef179934ee3418d231a5e16c42dd844d244a34c49818d350a3a10542778ca69317348c6938d2f06a616c41ae85bb1a760afc291898a9a53193c0e7817f103a206491388c1282e4ab46998d3508960fe469884170cea1a7a5dac3a91781266e3e48bd0852316c42de849d06a605242dd87bb0a460a445d98a8d17a62f3438380f91ae50a4623a8dcf1bd2359c1488bb6931713d41498bb492ef25dc02280391a0d))) (q (ReplayFast.packedGroup 6 0x347a578cd090d020d7c1ac83fb0822107420a80c71a2e343c1288ad98cba4f72540c1111a120234a7181c91a2e197c311c791275d0446046808b00ae016c02a862315022f440888d31019a353a540ca811a42034c6a84a81819a034469946239a4a033469f4111811a022c02a8623029205d41ac83530a5a0ee4046808b00aa188c2db814902ee016400385b10c262a040888a9382663582088c08b000e05240ba81770b6216dc3098a81011a015431180570b76016c2a8835906be01641278111026634f2311c6231a692a0617e844100e904460a58149019a089456c81330232348c5f6832502110236045804706be05242db83590b7634ac0888d47019e342c6e0805700b2016c5e88d791b4e093c6df8dc30aa20604340852d011a0ff656c80b9162502361de8077016e02d41fe8a9310ce045c04687da8323369c6bc835906ba36ec17a82c715e202d45f6411180aa342a045c19102222f144fd808a94f72a0453d8417084637b2540cddd1bc610746f04a7ba5f237ba4fdc663007211044fd408ba5de0d4c1af8111260600dc1098d37178a022c6938035004a05245e88b3b1a46359c6b681eb1502108c53d881d0122489c8664b3b8b7616c401a851d0c9a00dc0128149167634bc0f58d3510b213bc4318a850fc203cc0c94b3b82922cec07a8a7a9a4f00d401b81490b6216ec4bb8d271abe2f446cf851d09de2cec0478a84a5df04449818035006e34dc9778bc50116074c0e794e11b26357c5e88d9f12ea04cc6ba530380d6044297fc0b71a414be620a8dfa9a6f4bbc69b808b23ca03346aa52ef978a04440c885b706b2196422686af0d064852976c64d1fb536560488b389a5f365469752458d724d827bcc14b029a0f0c01c8022978b2f1404591e51ef203446904f799ef22f12837c61302ed34a61af83591a5136560f58d94978b34cc04580cd23ca3542491c03712450446045811117893de6069808a981f1e443e14bb58e1a1bf24f9c18711f319641ae85bb0d720fdc32187970f221bf23f4c70d0f6d044608887e91a2d0a4621e82908fd327cc045819106be0d4c32c87e9042633fc5da906f1a22346c33c814d029648c4687802b06be0d4c1ac86af0d5a11240668d151a02242c128934f058623e468f90bd0f221d4468283b91a1a14b41d48c8e91f31ab43af86af082214ac3238d1d11f247ec68681371a052ed668d814d029648c41af83590d121a1c3428d3b1a1209440208227181e3de45da4c0f9a06347c6888d0f0b6e16c42dd8d150a9e1474277852b181d485634287c6a0df10cc3574d2984a2242a59ec65906a616c435786b30c621e543db86d88fd3064432787e891f31e5c356464f8cb216c42dd8489087e4e8c1f386dd0dbe18c447c864f25dd1fa64f98cff0322196404587e90db618c41af8359167a479412a81ba967b0d7c1ac8251121634a23f4cd0f1a3619641af83590b6216ec3f48b3d1a120944113906f29aa441468e8d030a4613d4609506f8cb22cf46848227176b34341a9835907720ea45fb4b3d86a60d7434486ad272e248c9a7871b00820c9c15d47e99a3619641a985b11a0e1fa48378b3d039a485259ecd070fd207ac59e8d0d06a60d641dc8bb4967b16dc2dd81bd21863de468f8d050aa634542978b3ca0df341c0f58d1b06be0d646848251044e2eba3f4cd070cde1a243438d0929c63444113805320de1fa40d652159a1a1ab43cb87b693e7064435c92150cb249144f952ad86a616c497652458d0616dc1ac86ad29124d3a90ac1111a2d325e02094a893e71a0ca6e44098f0a0ea44f9411183220d7c0a58353029a04442048c97241248c4109896ea41310441fc8dcb9a22105c6874d739a26108468744098812325e0458bc59ae633fa4d7c7691a3d188e0668d528813102408884110116064467f8d1b1a0e19c432681cf25f2206446080cd0d3a34044d78d11083a105c68a8d0f0cc612241f3850f0eea3472204c1110822022c1af814b06b205349188cff1a36343c33884170846344468a89af1a02095420481c91e9a3422204c14d029606141e280230082340c03b92311a1e00ac32583bb25e2102490e92191a3e341429386950ed2012406f8d090d3a0b3431149af86be0d640a680cb242a49624b7c66312dd0a4628783e68223325c148808b135e343c0888d1519fe372c5e28d129b9710c48f28d1b06be0d64680825504522ff264bc291135e044468a869717a2344468d8d0f19fe16f42d88d13092e115423884a1192d0a460c886b919fe26bc687802b0c96044468a808b06a616c45e28d130522344433a8dcb26aa23048f88819253e2a042348d07030a199436c8de90d1625840894de98b6e0d643e14dcb8b6e0d640e481d31a1234340de87c2978b192c9a491f111822f149aa869b0392074c3b48d091a1a06f468f4bc58cde19cc33a8d1f1a2215048fe4a81839e4be24d7ccff011606441af814b06a6053491882131a0e07ac0e792091a361ae433183c30296053436e8bc912fa0f7401141118116052c0a6811119fe343c9188d07039e4be440c88c10f0205340a592311a0e073c30a498b80861cba4b7c48926c904460458781022125560a581490082042a088c9550c9633fc686802b0222073c0e48d071a1225bc42c85571a0647ec68e496f837a347c33994728223044433986771a3e) (q (ReplayFast.packedGroup 6 0xd746b48ded1bba13bc4fd89a79a56271c15b828d134d27ee2de85b70b6216ec6df808b039a248c9e649a3829a052c02c8187004606ac4fd89a31b86022c0e689231b3d268e6b6835306ba34ac3ef908b138e0adc6ff8d53051a12a44d149fb829a052c02c8187004614b452749c79a56422c00249379b6a24dc0e381c3026a370c6958d9e92eb052c0a689c3138e008a0c8c1ab167a368c32c83530b6e0d742dd943100de015402d85511b6a06446b08db11a8636b429689751a564f7415b8d8f1b6e0a342548c3892eb19646d381cd12ea363a0c8cdb50b6e16ec2a881ab06ba0d6417a835f038e070c4fd824f1b16361c6a3852d032127ee32c835f06b234ac9ee8d971a8209644fd8da49b6b35dc0e381c31af234ac6ba4d8b9b86071c6d84d879b5a071c6df4b3d83562cf46c58d871b4735ec6b28da18266374a6c5cb3d0cb205242db85b10d121abc226906e9b0f00dc6c38d9f026a35d26c3c1c3126e35da59ec033007216f42d88bd1089e125c59e4d4b8356352c6c34d899abe35be6ea8da1038636ca6afcd5f03a2072c6c74d5f9b2607146d44d4b806635bc6af8d7b1aca34b40998dd317a242dc6e880cf1a95357e01b81d11aea04c46af4d6f9b0a35bc0988dd49b0f06ac6b1cd871baa358c6958da1038603c46d94d63835637546b18dc5038e36ca6c3c1ab1b0e358c6c48da7039636ea6c4c1d3039236a26b1c0591ac5361e0d58d2b1b0e07440e280f11b51361e6c981cb01e2363a6b8c48d258d27ee11684a928662b52088c5b706be0d6412c85bb0aa2360c69f8d771afe36246c6852b045a04420d5c35f06b216c42dd81ab260635c4003805500b2016c02b824f1aee35e469f8d7f039207041128d851aea2f1488292611b1227ec6ae8d8b0a4612a46be84f5180535c69818d63a752022a491c211124534e62db85bb00ea10d4225854e9a5700dc4aa4d198cb21b7262dc659210506ae0d58033000e34bc1db808a92d30d4c2d886df0dba19843db461b8296053431d863d004506ae9818c5b0c3625a4035805500b2016c0d58d1925ea04542db85bb0aa20bf449b81c1000934665e2865900b6016402a86231a6925a662d861b12d201c47bc81871a3125a6331811506be16dc1ac85bb00aa016402d824f1a3206ac5e2943d0ab2001469a81c112d236bc6a18dad1b7237846954d358b6e04542dd855906b20d7c1278dc11a8e36fc6d38dc91b9a37841168d2b8a6230120d5d4e10355346622394e5035737140d58da698b719944aa897592ea067a549cd351a8d290e34586ea93f716c42dd844728d6316c28f49758422023230dc9fb00ea01ac208844b089a10d4023805500b20bf449b89750cca25540cf82110c3635bc0998dfa8c37060433b81c91a8e34ac6e18dbf0c36358a4bac9750266367c0e28dfa92eb35bc0e28d5e92ab081ca494937952636c2464c9371bee34e4208934b1bca25546d180310cae3464225844d086a37f47008df10cea290c0e281d11b6a375c4ba8d871192219c8f88fdf1ae200d417e497592ea470a521cd39126e37dc68c84351be211347008675089637f49a58de512aa368c32b84110296290c42d91f1253a2304464920b25be361c702878700ae375c1738124948734e449b8df71a32112c6fe934b1bca25546d18657006210440a5814927fa3f7c2738d71006a042a4aac955006e34624aacd39126e37dc4aa8e01089a34624aad34b1a7224dc6fb85b10b76346422593650a36255449b8df71a7234642258dfd26ca380c3bd934b1bca13b42dd85b10a3610d46f886750c960614208814b06a60d740a68d71005e3f7c42d929d1192361c02b80230c5a290c0d082bb064e04929b2cd39126e37dc68c844b1bfa49846eb9365026e35c29b2c14b02920ad408451e98cd247a29a5c9371bee34e42208d18a60705249834dc7807e122c9634d5786be0d4c0a4814d014e02ac01e8214926f24dc69cc0751a3124de9a58d571a7237c425185b71a324d946e38da30b76111c2228e011bfa24dc7bc805900ae36d46c38551038a14b45c6493788224d2c6ab8d391be2128c0268d1926ca111c7008675233e21bca158dc71b46061c49b8db5016a07140d64d39a6ca4c0c69c803f1a3210bc02d8d3b24314e8e0a5814d030e019c0115365896a16c42de849526064d9469c538f8066029a9b2d2c7006634629a5d34b23c94d8612280c6a67f16f40a485b1029a02ac052803f0929371e9818d39096a16f40a585b1029a00f499f93031a724d2c6ab936101a2371a9b0c03d0292053410280a4a697015468c533fa46212549635303a6063462977c23d25dd4c0e06790b71aad4be6030890aa5df053402f80caa16f01548f24f4d9b8237e489b8dae9bc7355420d8d4e9bc312942518df29acf019c7a64855905e215269bcd0119fe033c6894d359aaa07246a14d318296052499f4d2f829205d2693c7990f6d34960a481769a431f145e2c015002e1a0c47c4a8d9a22106c20e8dcb1a262a3468a4b3b8266340a578c68d26c527ce34793628e8b1ae4347835906ba19644f983f7255e1d1417c4a818cb21aba088c4a91809023604681111502033467f4a81822233fc088808d0116011c1a9814906b2034c6898d0100c2017c02e8d111a123414340817502ee18441dc8d150a5a2bc4437942b216e098454081b1059a) (ReplayFast.packedGroup 6 0x128c5fc80b51601271e5e889c71bde345c6e28d2105fa37d46be80551b6603446f14d7da74a022a690c9c705fa10446be8445089636e46908dc51bde37d46d991e501a235526d9c05900aa36cc9888d549b73001c019808a9a4336e44648149029a34840464db9811a104417e88c906be05242db83590b76053405280a703d211a43678d9f1b72011c02c805500ae36dc1278a430ab200143268da31b5737746ef8dab262235326dcc149029a029c23480a503d236e43258da323ca35026dcd1e51b4d36d60298da49b4700c46da4d9f9b2236f40188db89afb271c464808d1a22345c6cf8d7d08a9367e33a808d082210f456acad51a1d2f3658182931e352b5632588c9091a0bf40a48d71015600f40f48d071fb635e24e3c9c7089e110c68584491192196417e8ad51bc21a0c76d8bcc9b0f1a0402980c9257606b25e6c6831192113c2218d0f011a104417e8149029a2f346c38da2979b19649804ad5938e113c2218d0f011a1044464865905fa1a240d58bcd15aa367c6d1cd0d1a0e00c432b85bd02960d4c2db835d0b760ae468e90cb103a489c9fe8b0309ce05946814ad59192196456a8bcd8d123b6a56ac44f1a3e232404681ab05fa2b546868d0b06a60d641dc876d0752324a56ac44f1a1a341c1a9835d0f2a0ae468e828f16a5271e4648659179a232432c93dd011a2b540038149029a271c0f480a4938f232456a800705fa19644e380471b4635c416c80551b6f0bf46db88c90292053405282111b8536de2de85b70b6216ec6db8de71bf237cc83f8d589b8735046d38d79102e032489b8f4d01a2350a6d3cddf01a235326a0c07301a235026d1c2fd119205240a6808d1a36342416c91371a1e3784411848d103202b40f482111a0e35e6018865725312b5617e88c90cb2271c04582d915aa00cc6d18de095ab232404582d90cb20bf430d8d3b255a1b642468de4938f0d7c1ac82511a1636fc6d38dc3138e022c0198d3b0d5d271e6df80531b92015402b8d47138e35e4254822d104a50ec56a4de59a5237946df8dc11b92369c6de8d4700a6104c4664de581164e946f0cd111a26346c6878d0908263c3a6ebc06123c937561af8359252937460a4814d1a41373600b92b89b8719e43408db69b7716dc1ac92749b730bf44648149029a029c052846903d208446c886571b6b4a7c8f692989b6335c40464dada586022a6d2c68125e5368e003808b089212342664d9f8cb24c826cbc46903d202aa6c5c68708662a026c4c185007a008a6c3c211007a02926bec03f09264b1a6b4c6632341358e1af8359288e2bc269cc6f10c85348610880a4978b12245e24c0f8c964a7a5e2c1130db12cee2149324938f19ec89b81ad045a351a4bac68d0dd51d162448f7485fb232417e81af032202346858d170356073c68341af835e1d140d5808b0b6e0d6469048f9864e04a20d5c03d03551d160c885b706b2342c68387450322073468685b706b2303a3a2c3f70f891c26a718d0a85fb232417e8d388c8f1a0c35c865906a60d740c28955040e0104007819d0db623e4a6082ba8aaf1a24927823f002e018c3a281b885fb196417e86231bd10bf617e81910b6e0d642ab8d0500c642f49a287c68aaf06446988d0d026a345217ec1911a62345417e8d051676064417e8d051a1234c468a86590b6e0d641ae85bb0c4a30e4311855305fe347c33f82cd0a5e155c4ba8bc50f8d155e0c886590c46347c6988d15004a010c6878d630c8e31dc9bf92be85fb0644684855705fa30e4312c04112a90bf60c88d311a2a19640a585b70b76188c8828d1f1a0e19fc38482c30c4a343c17e8d630062001c09385270a9e1a1c35686478ebe1e5c3238d1c8c4b0b0c0c886590c46347c33f91051a0e34540a581490086189408581091a3a4afc273828b0caa1bbc38588cf26e60c9c39f93710a563442384c5b70b76481409486b780ca153a2abc1910cb216dc1ac85570ca630e431187c28ca701144aa45578322340c6988d151a1e155c31281371a19189632c85b706b2188c3cb83f70f8d155e6b181911a62345468184ef005e0eec68481810cb23474329855710b6217c4688d690c46347c33f92bf0dde4f54384862505261eac35b89c71a0d35a60c8835306ba30e415d8207272d358e0c88d311a2a104420a8c5b1a2134e646493031a71354e9778d009a73064469c89a39a1a268c68b4d39832234c44aa80411a1a340c09b8d149a6306442de83530b620d745e893031a6219944aa8207008200f4022819d092e0aec6a98d4b25de34e26a9cd190f2a4f226a5cd171a12072c6864d3997a234c44aa803d032234da698d303032216dc1ac8c391a1a268c68b86590d121ab43c789fb0f8d30e66838d0903863432491c149029a248a59ec0431a61269e4d38d1693f71a3c11f9362938f081c36d49a79a12071468349a383a2341a49bc6891501248e10680a483571994108819e8323248c0c880570356052c0a485b70b6249e404581271a5601d40bb85870c2634e485e8d88832306ac0c880351ac6248e0a485b70b6201d40bb844d089e184a0c8cd4b25ea2cf40d5814b0b6e16ec0a68da303221134223843b0aa224dc0c380590046271c4d180590b7616c428e81ab1aba360c6be84ef134e35e404581cd124635d24d3c35306ba269a4e3c0590b7616c428e81ab06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x295c4608113103201dc36d404b8092009c0b28d171a1e192c025845b0a82104408882fd119227ec9b191fd1a12087c0238677283606b2025c049004e10440b28d1702220bf4464843115e2345410f823f048a3424680867700961e04a0781ac8093009c20888c90d72059468b811105fa34444fd93631a1209140248d871a02128c40b885b1a2601dc4b7896902ff343c234848d181e00ac67f407782ca345c08882fd119207a4106820719fe341c014817e8093044417e821f047e36d46844027804e232435c81651a2e012403b83c507f24bc40038d151676108c68740779b96198c0d440498452059468b82fd009234743ba8b7a8093232435c82fd0cc21bc46e683f923ca34446808bb3009224d405b8a008093190c95789311a1202dc05a8da4804f08a446486b902ca345c20480272716282c5038d391a39009e68981651a2e102411488c90d720bf46b981a9084a0b6485893311a2a33fc6828d010a8201dc0249353000e019c9a093051a12347468181810cee19243ba802701be1a7452f86a2881308a40b28d171192198c3308d7327163472114c2290e92501a114c75f1192102433182288813344446486b902ca345c08882fd1a1e372c32592df117e361c4fd8d088453232435c81651a2e0bf45bc81a9878634441a985b1151a106c0068bc51a25059646483530b6219640b28d1112e61ae43418de903521044355878f0f1234543db841508321b6468784891a2506a611488c912e61a0c35c81651a2206a4684805305fa4aec6d24229919204444b986471a0e1a0c0b28d1103523424029865905fa4d8c10f824526b2340441184a31032344c11481e91af2429c687422982ca34444b9811111921a0c9b182451a02128c68982fd03523424029821f26b2208c6f486471a0e1ae432c83530b62193c36d8d0f0f6e08a43c484110d5506a646481110b6e0d642ab87c482cb232408882fd02ca4bbc49b85571a0210cc68d8d13094a2e420b2c8c91b16342434388c90222196417e8d13104a375c680804b094a059468d821f0d72191c3398d07086e34540d4842d1046102468741a99192196417e81ad035219fc68f840f1a0a0b1c3118d0c904b375c684835f06b234044128d1b04b208b460448259a26232432c82fd0b6e16c435c8673086e34543098605171d19ce34386ab243236ec6e64409883e08a601891f1103243346bc846903d234620b2c4a526c6346a088c11102ca344c68588ad01a234020b2c8ad0ce6044468a808d05fa23241af814906b212344e38229049e09540b28d17081234441e293a31ad2009401d803d1a1e48246818d07015613bc0f48f80881304440b28d17119219cc68a808d083a19d46b8803f15a9059646488ad06be0d6411482550d7253344e38111011a12343398d151a160bf42de814b06a616dc2dd814d0cb206ac8c49225276a1b646838d0f1a2207a401884151f02139c27684ef1a3a340c98d803b02ca34341dc80230e361022114c9c7104a49244128187138e04444568d010ce63454685808d05fa232468b88cd1a3608a433888d91a220f149d18d690076343c7b98d0291b3052c0a683f1083a12a44c78bf9004600fc22b48cd904a27cc4644825938e04444568d010ce6345468582fd11923424112804b11b234449ac882510da29ec68b841d119a4d1c68d93f71a3d29ee08888c90ce634544e388ad1a02342402588d91a22023417e91891a1e105446692451a352366684808d1a1635a46b18d0f1a3623646c58d1691b3192c21188d8938f023446480071ae122b604688c91b5a001c6b881111b5a018468886731a2a0174682852d0b6e16ec2a882fd0b62344c309860517350446456808b258622b40458db9119237440888411258e124c6cf814d029202940f484691ae20bf46d38b011a8122b608884111b7219cc46485b70b76016c02c805500ae15440468db1258e374424989c7000904460468db90ce623240a485b70b7605346b880a51ba20b640f488ad1a76011c02d805900aa015c2a88005138e29ec34186851b6e34d408849c7829a052405281e9258e11a44648dd105fa367c5808daa915b23246dc82d9115a271c0364b018cae368a4e3cdb9258e23240a68149014a1b3c0f48dd11ae219cc023805b00b2015453d8dd51b6e367a456c8c91b724b1c0a68149014a1b5435746738ce622b402d84391af919ce45683c505fa23240a4808d138e104421884370856344c68b8d0f0c962c049d18025007600f46818d07179a34743308c5b11824fac34f8d1b0ce61ae495786f11a3d316e8f888192526365c6bc4b018856343c21b8d171a16104468486771e324d5468088bf00c20324580868d25f247f410f8543035a013c6824b0180c234a24e3cb01011a232416c88ad18b6345c5e88d72915b22b469089c71192023416c8dcb16030bf45bc48ad9a4235f45e889c71a42015458088ad1bd603446a748ad85fa34844e38bd116020d6402c835f00aa093c2db85bd00ae23242d885bb1a6635446a18d3f08363c3c4568d5927ee356a699c2fd1a42271c5e88b0100b2015c0238db9119205240a68d33011a034416c80a5014e37446ef81e908d201cc3258da29a670ef417e88c9082e106c6ef8daf1b02198c95382d903024dd42888d33104650546b54b0186b201641af8055049e36fc6e08d470836) (ReplayFast.packedGroup 6 0x33ea865c31f061a2d8263ed2b50e15307e60f8b2d1ac631f285dc28105712e8e5d18c7ca16f1d6c3e34d33829234cc1b050a7867a0eaa850c6e924a9422e37486e71bbd41fe3a592eb0f6d41d638d8a00a0df1f04808c5fd0eb92ad655a8fdf89723342702c0b71c0937166e287ec90ab2154a514fdda6ba18526ffcdff168d3f6e8e581129fb30d5c10d4f81a36636927bcc3690c292e8e5d181a7183d3dde1c98da49ee71c7c3d34f5188ea44ea7a6c5ab28e13c6e1aa82b69e3312d406d4f1783be0d82787c38103321c7c15c47e787561f9c06d4dd581463752702d1cf1021380e70083f30b4a14e2700c4bd07e612b26facdf5075537fe5628d69173537f61cc816e8203135c934409f8202027a6b4c0b5073235a26e2d1b31b8934ce1c081fd1a6505860b080a3256d37ee39582ba9bf320c44004dc595e6319c2fb8af31b8a05ba6fbc5f724f537d68da81689be70f1450a4d738ba21b246b94df18c4e4ec26f7c11d0279368e6d183609bd70d6c1a8835f1b91379e1ad83510571379622c848908ad31ce639811b15e51bf614186fc9bc70ae415d8041033d378614080229bbf0e048e091dd0506190a6eec5df07b2351c28d4dd7a4520e64a464dd58bce059a6bec08702cd215e3ac8d7c8fcf1f9c42b4dbf84a236fc12a4dd18b6216f499f849a9b9700fc22d4dc9a3ba3c5c1b04dc598ce02dc5794dc3807a3f726e0c06108ad36fe02f934e9b7b0a0c1b04dbb823e05a26dccc1d016a2caa6cfc62b0c4e1d72662c3811b3d301e66984b919892c5658a8c07016e2b6a58ac0b501722c5239ac735171d36de01c91c29b6746d41d543d587020a6c1ea4db1807e0fba6d7c6f70c8536b624684ce9b57116c228805b23f9369e0ed8381022247141094ab59986028c55a4da5816e17dc0b74da383be1baa6cfc2151b2f0a6c1b04d8b8f9633e26c4c10502cd361e37486429afb1d543214d79817212e406d4d73812635c625c94809a6b1b2469a4d6b83be428a6b4c5f502dd358e05a8d5b823205a26acc6e72145354e01e8f769a9f047c2fa816c9a8f16e424a4d438702041405181669a831754a5a4d39842e086c0ed82749a6b024c0f94d3382b20ada694c093297d34861cc92808257104c095496f8bc625ba235c5a108d5347e1b993c69a37195c8084d198cea428230bc4210c2d341e20d941891b3199c46c4cff8bea5362654c36f2801316e0e59286918f01444634c0f80ba049a5e6c02921752f160178fde84fb060c13e4bb383a249c23eac1830fa9263e1b9898e8ce70e14339464f86ee193a148c05b05212dee01890cc9677014c9ac4b038cd25352580c68726d52b560178b0295870dd4a424aa58cbe0682107c03d041d2a361e292f0915701444554771a2ce1d8c3b8876f22b1102615284088353199c0d44a8b878a4e8a53dc0451ea1295e1bf949c940317a4a5649f380ce46ba4e3c04524a526be1cf926b28221f0a4c7c5d3298525de2e98803298525be0d586650342040c0b349698b9a03d41bb8154926b17ec974493186ce09a41d548d987ce179ca5c48cd8b9e52d230ac5d30c2922b61cb8313023205a4408880f1066211c8de4825a4ce05b240bc16f271a036a3c1c5f5023605b2351c45f0b9616a2339c71b0f69194e128825500f25092327c5d502ad191e36b92628c4b17fc0bd46158122055a2abc5f70f861efc1c686e3095350340b743478e8e4dea162c347071e0eac162822e891f120c24785be85ab198447742d385aa0d0416944338bee484c0b541638076058c9b493168813038c98c4291886a4e920d4c043158505fe342878f0d6105967128e27039238ba065ce250382388a03bc11b023a2bda025c57d0af615b46544049829605346c4402782ca345c17e88c9004e19bc31a84091a2201dc0038047151a012c06592df118222fc02480c9253a344c8cf817f0946346c680868f0d1601746848d1f26123412065c1651a2e2324088864b0c9a343c3298d06809710240b28d17119201dc0038a8d004e189c33780cb0c9a19246838d1d009653543c18d0c819710240b28d17119201dc0038a8d004e18d417e80cb0092344c0bf8d1b0d1626ba065c66f1fb101de2048d11004e189c0b28d171192052c1a9835d029a34ec06580771b96107420b9231007e010c2448d1512ee33fc68182911a3a0afc14981a880ef059468b80271a7610cc0658111081234442ab866f05fa012441188671182467c1fd86a100ee479468d84a91a0110ce325864d12ed01de347868b1a12347c39c925c8093009c318862702ca345c46491f11032012403b86dc8197344c2048d1102ca345c20d81110aae009c69d80cb0865155e029804d1aa63422065c14d0942128c68d80cb1a0110ce01284091a22009c31886270cde059468b82fd119205248cf886723e2206403b86dd08d2303c687897700860f741f2864d0326340c55280f9193d10c68f88c0e819709140654409804e1a341ac85b7151508a60039218835b232408882070cca0d4c1ae8625057606720d4c1491532024461a417f8ce21a7c45f80c9000e011c83a8d112746018468493ff1a01012e0b28d1702220bf4464820700ee4bb46834027804e25ca024c48902fd009e6f488c90d72059468b82fd06a616dc2d88027082201241e2804b0cc610ac2148d151a26184c3c086050c2a)) (q (ReplayFast.packedGroup 6 0x4c0498f82b6a60b0e8ca445301856e19a415d4ac382f605dc1c1804b073e2b0a4c9c5f50ac6264a97cc10525d904e640787fb0271459e0b38dcd1f6d307e371948c97472cb460f8ba322cd14962928360a5e74e3406a52f180ba0492977c32302854bb62c291b8a5d30c3c09c52df8e960be2963c5df09294afe1918140a4c30de4561c2710771239e1ba8ac311ce34d2418c399236620c40b782310bd6498286fc1d121bd494e4049252a5770e7c1dc5295811e4a52117c813045d2eb673b8e6303a239fa5a3cb4704be098459f4b47968e099c5d64ce18aee3382025c04b02f54ae625c92b78172036295ac73909ae20962fa8824a55b46b406e5291a766050a924c5cf249147269d48033239146f68de8e90a50b0e5c40b525d8b9e0da4924c0f502a93ee602a8059049d37169a7824e80973ee46e2804b1a4a05dc913c3810bd22804a4182b1053e4f9c0b352158562059a8dfc381053649228dece65038a39d28d7c0f529553ee61d78dc49eb30e7413683b89e2f0e040cb91ae9c670e040cb925c9b7f0e043238dbe9b8b0e041cf8dc5077137fe9d580350026042a179c30f05e5371602583810c8e0ec40bb8dbf829217a450094830d9a08343d882a502cd34ce34486ac98cf02440a94c1d86ee18520b8c171101d012e0258c1b873e05ea55ac377237d264e26b882483af17f49af404b82f6012c0ed826d1326075c0bb814f029246f455a86930d1e1f0255ac325065609b40ed8381269e36fc00b8059099e30446ef8199042a084c1fb8ab500e62e7c60bcec1039e3a32608c6b91989264e025826d03ae0cac02581db02ee46f40a4814f049e47843738993198a133c02a80610d8e0fdc36c86631b4e115455a8caf178b3b047558b93882e3ad24c9c1db0702030c8f292c3003a084c0cc908a92bb09fc17a41d7809609b46ff404b9eb2012c0bd8325280651443e0404b809605ea0b8c7fb0281012e7ac804b07020cac192895d02ee05240b88b9313262fbc5798261016a0e640638c6706c2389c2fb81d700b6205c6eb84a11f21264e1c081491e2e0044180899317362b6c08c8397162a05a440787fb028204e42bb856d01de304460b8dd50bc6136c2fe93c4973709840d392ad00aa2c547c14b9386560c940b8838106b60a7c14d8213010e2e4c5f78af304c202d41cc8dc501a92e4e4c98c1b16ef09840d392ad21c61dd43bb90df25ea43724c9cc1d1b7209840d392ad00aa3e0a0b8c149002a0c041c08b4717422d8439a8ac5072a04646b1880f0ff6211c0b882791e2e264a4e5c0ef020a4a4409e499382720504077855b0aee15b42be8b9317362ddc2f184db0bfa531c28f87c30eae22e20b8c17105a22e6c39b825692bb33ec0258f5913960e0419281770292264c195895d178a0d849428bcd162a032a5e6cb151c4d2f161c093ab27520afc10b81671b1219842d5872b0de21f0a4e5c32b064a05dc4c9814906020e045a38ba116c21cd456283950232358c40787fb06c24a144e58e21064a04a42fe87c324d61cdc3718d331159272e9d481411b124a424aec1490702065c157806b12ba48541308c1d06c24a140fe8d8918221c0471980cd1c39257615682af032e05241c0895d17421cd41b0928503fa4b040b38d890b5a16ac5c980ed0f861c042bb93871f71264e1c081e90516062c1ad82810536084c04b809d0046264c4e5895d103b09840d392ad20e24eac03a93a900d63f942088f1d004a00e486b8657032a20749138bc5179a437422590daa55b09840d38e74a4a723a43d7524983fe0d8290ac36103fe433674a87ad1d253d660bd804b1bff0e041dc4d439c4e38440678e8c9a6709845cf4d0180ae04925c7d2a5242a1ab2179c32318f508ce192817a80973d64025413f8bc6350a025c38102f6012c09f827f04660bcc17c86930376017c02c874b1a022e3c7ad4d019a662c546804d3384fe0e041b081f7162a34ca6f3c59508ad34ce7118e2903a238ba5c7c1990cb60ae2179c04b027e018c179924f24950c463f887fc846709fc0d2825b07022d1c39a8ac5073241e46ff8811106608cc11786e303ae4924935413fa462012e60d8381062209fc5cf926702ee052478b82f5219a045417b87590eb61d541b08d3323ba07dc6f38d89056e145445c872b01de3edc32d806508ae2ca405a839902d2203c3fd8cf90646012c09f4311973e2e3c63c831118353d6e35692a50d0a1f02188c1a7165202d467c831124a52e3e12d8b8f294a04a463c8f5b15b6031c1878119162a3d7a7add4a5034e4ab405a8119018e3d6a956cb23061e047481052a7a5fa470a5c7cb470e6a2d845628119072a52940b48129173620440bb87f1018e3d6c7af82c9171e04145c981018ac604025c7c3811baa2e146bc8b8ea53f13942df52958c9e46b406a529386463a72943c7ad1d494a061bb93d7237d49d61508360a4e30c3c7c250cd8702015c03581972199499e13f874b05ed498637187c4a4bb00cc1095253818e3e12924c5b706c148c6a28949b0f81482e44787f8a4130954127868f239f01649a751c98022029a350c4110d41471642187f6a1170e9484551bd8702375405182ad042546be04e8212a313158c8e45167902202d4419822ea2770464168513787e6447a671c57d0aea338a6c4c5e31b11441625e80daa19b00d415b4d8b9b16) (q (ReplayFast.packedGroup 6 0x39e07394038df20a22a00c27b27ff0e5c65253f18cc21cca9f5c3871ba94f9e01a93d7a38640329eac2c303614f360b391fb04254f2e0e28ec0a79302d440b53bf973e06345ef539fa75600d4009810e827304e40b652798ea2049a807cb9f17be06341be839b06520ee45948271063649e404380931986179c0b3939f1cce4eac0d98057201d49e693c92e5033600dc70952799cce3c2c01980f124f2403e80793bf023633b29e3c37f26230e6c98853c386fe25629dbc20d02cd4ed61b28296a763010410953af841a09ca9d1c221059d4e5e07b94aaa717203c423913aa70f15f40a1513b84f60c1c89d537f813a059a9bdc6f502013f767ee8da48fd30e243f44ba3803600545d148a78606229a9bac6670e614dc610986b90cca1b62420c36f108205529b5c01b002a03029b4c08108cd4d9636686d310ad16163a48584a6b318a439653558bbe16fc24285229bdf15b46f7534b807604229a3c28705ed0a5613d8294a68b18fc0108288a67f006400580a6a637006405346478712191a988c329077125662f08958a613117c25c84ae908303e442052e9850a0be22c2c5852625459e8d99166a55b006c00680a4a45f179491752938ba635c293ec6c7292d494e1bf87b6a45f1b4438b87b2a16f0e8c85b46a58bca498c3db86cb0da21a92901c7190f65031600380c4a2cf213c49850cb816e33fa837d311100920ae124882a9fbf16443d34df38cca37ca275c1db23b6085401e8aa4846b08d42754df3806e06826e6c2672529361e07992809a9f0c6c1918c4699cb134403948a799ca229a38ec71d0e1e0402678c5d519513396a6883aa99c71c743d3415586de173c07c815499c300d40844b47968e2ca266dc3971a9d3356313872c996301147864ca5823e17d4168945b02d92106420829698f7002c009806a98e71c743214c558baa0ddc929864e980f00f48094bef803600340534b2b8b6a125a562c03d00760ada117c73705a104063738d86809705ec0808385009608bc19287f5958a31ca179cc0718f108be117839d02020e140258d2507720bcc13f907918aa4d6c11d81770f6e257417b8ca50e261c943ac916685e708bc1ce8101070a4a0c69291dd009605dc2f490752906280417987130e4a3d6c63d86dd013e2cac1ad82a502ce123424987f517de32c43748cdb04b132c63928713298237346f94befa586018402a84549657040450087252906012c117839d070a4774389907518f61b7404f83b904b62cac9418361173608e493585fd025214545f78c78995f001c0854ca582b24c225b0cfdf19851fd62cd87f516c2453263dc39d0c7618c4373906f135d31561ce85ab0b624f2c9354be1803a003c0524b6d87ca041c9004b61995e3342596c41116f51fd66718ca50aee32c2179cb6105e62e82119d0cb16da3152080c17b0fea2cb41178c7b074209fc119804b06f20c94692817717c2339411d907905ee33546788737016e04023fac17b045e08cc63d832506f20e8413f804b02ee05245f0920320f208ec4ae87f5013e470c2ca8cf9173e338494947f597be2e7c66187f519a1480e0a4832506f20e8413f823b24cd31ee63d817a8133078404c93d28feb024c6b984b910fa1fd4a5f4cd3871e0eaa639cc7318f131ee1198c7904b60de4639c177180f2e7c5948cd1072e04646fb85f7016e203c942922f0ff612e404392e924fa330a584c08f255a3502119cb09046605ec58483b302ee480c195830116562ca463c8cd102320e5c6fb80b7245e203c04387fb1b1233840a04b2398e6047408c8b22965731ec5958ba119a60e5c08c8df70bee02dc407922f250a1fec0438c0725d249f62f380ef02cd48be06a938d02d1480e0258ac4a33b18e4318875ca0231fec4074db98b06136c6c5c3d9240132be25e8cae96db0c3c5b64d638cc21b6a66dd35f0f8217f4637c6930eb92c26584817a98bf06240c3825097df0c4c5948ce1023240f25b0c2f306262d825f0c3831b1204149844bcda8b60b3a5dcc255233a09425d1c0c329992e6e15b9301033d2e1633286da96ef136c2c185df07b2146a5a3cdf719a12cfe5618063049d2c261178af386f2480a56dc03b007a0af2562cb9f04ce2f7a561c255049e1a3c9a749cb870a51fa473cd8b192120c62ef922e905701fc93e481da75200cc00880a4845f08bc0bd45258aee336a117c22f070a2b0c02583af1a4a05dc2f4948314020ac414f852502cd027e2f38383013d1cd69d593a902cd08be0bb8ac3009605ec19283af076e2d1c9188adb103a07641178b2d07322e8a117c1d900962b0c0bd8b47075e0c94195838306020dd41178af318f602d441887ed0fee20ac06a8d35010e317c6c485e718de059c2bb931a845f0dd43d481d9158605ec1d783252462012c5a3832b070605241808395045e239c39a8ac51062051c6b181190fee20ac4068811139634d41a58833170a09e411885e706c21b8c0b3807b03ce49ac3e086390c624042473c1d902f60edc0d38b9b1cea4eac5bb93a900d61bfc0b392fd11ce179c80f8119161108be1ca8db916562e846b181a7045d20760bd83b7064a0cac1458be117722cfc5cd881c95b72d1c5f78adb0232031c58a8bcd254e3d7240ecb77055e2072992c73927e14c7e27185bea63703bc0a15317901e4c463fd813ca5f31c842f192f8a613) (ReplayFast.packedGroup 6 0xbce17984c10cb2197c3c887890f1e549c85e951ca3271d2465550cda19a464c0e19286a3271eb473850cd8f5a3acc741841513e63af285ec7ad1ce23a940e181351d0642f47304f1184fe3c42286c5b90b5e146a269cbdb0d9232fa179c6a900ea1e3c3c487910d52197c32c865d09824334286826d0d0a547ca4d81bb0ea2004c003837b2a3e526c17582b92a460bcc0bb84d3014652ca269c4d32325548e39b817302121484a948c3318862f9c5728c3f0abe135c05a92688a1b1e243c886a90cbe196426090cd04e2143403a951f047e49ba8bac5f9287d1436a9287890f22197c15e878f0d52196432e82f322ea143403a84d1258e464ea958ec2a2eb1d242689175194e33742b284c7231945d62689175254654ac2ae84992a3a0564a915175a31a464c2769174aa57131c2628c9aaa4b1e4435486590982549403a952986363a82a93c6a900e954963c787890d52196432e95252a4e01d46198c45098e134476155278a422edc0b9807511c22a640478e1aaa4b1e3c3c486a90cb230cc61f80750aea5472866c0752199548ea7893a4aa3f39bc75081c31d0143367378ea1039a4332a8dc5df0a35545e02c81baa31f1eb48ac51018f5a4402260c65d0cb21aa43c4878f2a36463c2604caf802632ba8c7c07516f254742ba952097030d5c1dc44c1973e1e3c3c486590cba546c35484c116f2547c2b78565172a545c5ce44c197022de45cf84c10aca2e0e3a48b9c89832e1c5bc8b9f09822e0c3d684d3231d2e0e269918c97032de403a95232a3a15d42b58b8127f22e0aa91d523079a15d48bdd17b0f5a45e2a91d51f2a432e542b585d70a36136c5ce551f80ea547676587ad1d99546e3c486592a2a2e9a9fcc5d727f154662ec932b0c25545e2ef93f8aa2b0dfc3da55138b8617b49a8d351295554462ee8166a373175c2c091b8a7d3534c9f486d8a6bb32a49ae8782aa1f0e943e0550d8d0e101a851c6cb2145542e05f940caa1316240bb5507829246fa933c32724cd319e2e98c66a82b0e24a0a4dbb872e36ea6acc1e31ab1532e1b794ca98bf0d7c08886c706a60862329cc5f0ca554160e781c121f9540ea5f8e8eaa033afc75684211d9153fe15c917d056d53f600c810aa9f70e341b041d383a6073473654f9869a0be2a7bc66707dd53d61c98782a9e7018c7db4dfd816a37f270acd43019a034470a4e0781a6381aa78c011000e0292a75ce8f29d638b26d8c4931b611b1685e854e83cb07943624b43968638b2a77c71f033219b2a6ecead29ba3b22a76cec9039239f2a56d4ad0a4553ae0668e16a9d30e143dd54e786aa0d3415c54e58032002c05454e381ca042aa70c5e90f752b6e56d92c89b130e0c6c448e58b922392a61d1e7040a1262a42d4c32909537e1b48156a9bb105c75b54db8d8e0442a6cc65b0cbe0ae2a6ac0d31c2d534632e83eca99b384c74380d31d3525de1b9826512ed531e1c294c10f75530ea6181c903a639daa61ce7f038e3a7a140c28105064a7aa5fce7d038239aaa5cc5e7092952b67ba82bc94df0244537547999b6278a83ec66520f93d4615694789557171c2e485c5155532b62bd85690af232b2644c10700d514362d785b90e52197428d45058a1a14125e1cf5122a12a866448bc3131e2a82a54c66307cd36c63318db0a9470d541a682bea68f00d415f475587461d549a34fd780b63f5aa4ec80b02d929d6049808f14e9365e1538d96975b5274a518e67038a2eb2a51d49d03962eb2a4ece6d1d3e070c5d6548d9d9239ac0e28e7ca913199c39554859cea3a440e58e86a87b197ca1e4b3780ba017c4ae4b35966a2cdaa3ccf75055e1482a38d1b324f537861c18149175747746f083609687034475f4b379686098412f8b3696872eac1338b42a8ab18cc313872aa6f7098c1358abaa4fb3c8c0f8908ca4074374163902e9bf70aec37893011bf5337e2b4857b0ae6337a59ac26904c609ac59a4c7382aa4d7466d422b8732051c115470f8e1e31ca6eac5e12405353e1a687c299f32804a3c948299a3198436e4b4794f6522c9728498965316c493e82fc9647178493987b690831c14420422ba366210c424816904560b3a58ac11f1ec11fd60bd82f3809605dc1be8b1505e60e7c19994a50fea2c8c1808b2919a231e45a3937b072e02dc2fb88110e6e04e43f287c101de1b8c6ea945485e72c541cf817706fa0ee412d82f299db0d8416b824e962b2c54194830120f233b258ad079162a353c676423b85d608ea676cb2919a233e467680b716c351c467f4b1582ee0df41cf83b9162a09b45b0500f8cb219843cf4b61a01e311258ac17706fa0e7c1dc907904e22c540638b9f16523114676831b02362d847af8e2928c23752a40d48f06c13f6e0a48fda9a9f353c5a8831d174151c62b6945b823605c2a2ad30919854e2e1cb938b1b494dee5948b4718f2511c6225345a68a4dea7edc5e91fb5511e1cb938aa87719a439652d5a5aa3e943c08fa2a5ab1e1496a54338a5a3e429dbc3870bd24edca415425860e3d7aa0dc5e30a39039e17680e6a3a701548e940c580120312a0cc009000e030a6d7d1cb1b5e16fa7b7cf851ede07147d254178316007c00a812705fd505636987170f692d8658a84cf16c23e82a08d08d0f02423aa07c39f06fe3d6c32d86590f6932961cb830504f632925a3cb4718f1)))) (q (q (ReplayFast.packedGroup 6 0x7ae0f58f42a31f17f42df5163882a107475751538b5649aa8a4c379257544f68a98411227a13448a4513d882244f426891538786454c89e9163082a343c8a0517b88463ae28b1d153227a0f146889140a2a734548a49141878e0f248a05149878a0f0c7568eb708263afa8a3c5d929894506307860b0b7d44f61e283c3226e3aa420c8eaaa26f107c20a8eb4a223434c60e5101802e003c03650f98af62982869c09127dd43360778ab4a193201444884f8a17b12e451650b98bf6472a857c7890f7d372e0198dcaa15744cc298902ea1334d24210947285bb0b74a1350038d721af412a4ffd8c4e18c436e4a8581ee03cc5424a7d969e03d453e4fd59d9239ac0e78e8e9efb00e441b4ad9888e2b6268cc64d039e3462799c5fb09a13c4e2ed9252951701145458f7c9e231dd49f14f0f888e01d2759c4bf1721368e01b930e997f19d4325947c994f0134251938091af014c46b4c9b8082434a648c5432721301e8f384cb259d2e7e0f69298970707b478949778cce46e243ec87d1012263a39fc52b0cfa1cfa150c2a1268525763c492d891bf0e4c1b2827b075608ac42748a781ea41bc92447e18d6601c434286ae8fb30e142ed947e8c8b0e7c3e14565823249ec18393168abf0abc603454b870247046d144c18a96501a179c46109350a463a8812484cb08146e1419591be14e20b1c0310329025688884ed220d01c617986a904ca01c45bc8c8306161d2c62e40718f1e1e243c886a90cbe196432e82f3012a130403880751d663ac2038c2650f22197c3c48163057a1e3c35486590cba0bcc04a84c1052201c42af841509da159475e8ed91ce243340e1875127823a0a2b2d3bb00b2016c87c81c32171157e179878f0f121e44354865f02c60994038855f0aca15be1878c568acb539c3a8827f191e3c3c15c8bc106a63c4499b8c8b04ce44da2afc74b06160c52038c2910f121e4432f878f0d52196432e82f3012a13042af951d05e62dbc13287910f12197c0b194e7057a1aa401a830d00e20c522afc55f17050a463c787890f221aa432f86590cba0bcc04a84c102c60994148830d0e960c5618f8b628523539c5b78c8d29920c3c62b8751191e15aca8e807180e2015c02c895c84cb0a443c487910cb219743c786a90cbe0bcc04a84c11906099465391930ac615ba148c7890f2219747ea8c9a84cb1e3c3c487910cb21aa432f865d05e60254260856f09ce09945bc95210af22e7a132c78f0cba058ca6487890f22197c15e810509ce196435482f3012a13042b780ef051619141489141214a099420a91490fb23a92132c03106d62a9c9fe88630e962ad43f08c5d0fe606541c7885104ca0eaa148c78f0cba058c3c487910cbe0af408286590d520bcc04a84c101de3f548c98aa70e96317408e928082c70bcc0b18c2f16a625dc14886a902c63f5461942918d52058c65f8c3282c71e3c3c487910d52197c32c865d05e60254260816316f2320c1b8873723261d2c62e838f023a09ac45341638f1e1e243c886a90cbe196432e82f3012a13040b185211e660c54148856519223ff4182828f18ae431c3a8856b191d3ff62b78415228e4f847504c918f22197c32c865d0f1e1e2435482f3012a1eb4260456599220a3c3d690ae85230c6c286856f0aca450464384150bbe4b1c8a48ea50522127218acf330f121e4432e831519363ccc18a8fd58f1e1e243c886590d52197c32e82f3012a13042b786850f5a44fc20a914726fa3a82799c78f0f12197427387910d52197c32c82f3012a13045b7874b16c60c0c2b787cd2a422e7a65fc65d0f221e2464d41638f1e1e243c886a90cbe196432e82f3012a13040b18b6f172a1c1c3a58b630606326e8a0878f0f121e4432c86a90cbe19741798095098215bc20a8c9a82c71e3c3c487910d52197c32c865d05e60254260868502c632fc64687071e660c1462b8751191e157c864919b03860a34a8e9101200600d4a184f338ade10548a4937d19f532fe3c787890f22196432e82f30d52197c04a84c102c60c542b7841519361eb48a38ea10e924dda64dc7890f221aa4342914926fa3a920b1c163191a0c548a08c918f5a44fa2b7d18f22ad15968b191592282107c20a847522a6452475282911e65058e383917b2282157c18a8305191e1d4462b4095a90619cc6ea94150f6a48bc3d985db012a32446438c2f1782320c5b78c8d079a06342b790aa812b15945bc8aa71866329c5e48c9b062a03e40c680951faa058c78545658aca2a1c5a98b9516822e1c5cf856f01f202541e68ffd02c63cda2b2c565062a25de185874b185515962b2838f227a25dc85e93bf0ade30fa4bbd0a5213213b45578bdb12ee32fa89ed13d213e4a1c0c68bdb079a2f3a943cc3f079a30d22b2c565227a1d2c94353bfa77e3112943cc71079a31822b2c56518e215bc63c45658ea23c44a8f90bd1886159462250bd831a4efc2b78bda9e230d341a790b113e60bd2260c2f30cba1aa43c887890f1e130464a4cfb9d2e13b475244c1996a2e9c18f90bd0af215ac2ba8cfb19ea4fe467442f38cba196432f86a90f221e243c7951509820bcc65a80751e223a7494385790ad615d467d8cf52a4633a2788c31b061e312c7888c80aa47151c2eb851aaa3f426420a909aa967070c73d52879d2e105474c50bd80ea3a72759c7ad1d65) (q (ReplayFast.packedGroup 6 0xc9491d43c3873a09b48f0400f9436003c0bb421181e61eba010c3252039003e5c092990bd2286c108837d0d5618ec31a862d078a008400b800f07861ee436e848d02ce043c83a806b0d5a3ccc2fe8de68423299c3558a1b09a20f1c9e185e306fa1aac31a862d078a005c00783c30f72280403586ad091a084422b43c78bc6286c3fa863b0c5a0f1c1e186db093a05641e48a0b0b222982505c6ab14361342491d2bd124607340e781c121d9248e49181c321bd255e1cf87c08d57299c4ab8a67001e007405283c7078652e4355863b0c5a1b6c5058a150d55282e1e28017078628049d484530f2a1152355ca0b14361fd431a862d1aa228b451e86aa945b28b49bb4d5194ce255c00b93a492af0f1c1e1849712ae1262516ca1b0fea12ec5164b8194363712533c63b0c5a1b7450d85991b8a454ca4b4a4f88363aa250dc59924dd27be1db8bac930307040e78e7e924743540e2910e88d7135c07a846b1075246e6d994f48b33166448d8b810fe9246e2cc84b51236003c1e383c30bb2451c85c84970d8e248c088491b8b3242f450d459994ce246c527800f003a166495489ef014a26024f7c5db1aa20d4c3dc45998b3227ba533ca4f123618ec31686db12ae299c51e937d0bf61fd2533c59914ce4aa49df87f494cf246c31d862d0dba293c533913d0fe9299e2cc93be92af18ec31693d10db916662cc891b149e18ec3168a6712ae295c9f086dc97c317bc3034a6797c237144c0c5fb0c1a18ec31686db078e0f0c8e5849d1192260453353e1949e44f630893e09b8b1fd44b0ca3d14c1255e0bb8599a5521fd451e8a4f12ae166c95487f5147a05242f191cb0bfa16624abc95725521fd451e8a1492af4aa44b08957099d258631d86350dd64aa43fa8a3d0292246c527862d001e371411f913d033e112c31a862d0d5a0edc5d689609b8b1ef42fe863b0c6a1bac95487f5147a0df40a4839f149e008400b801d0772030c2ca81271b8a0d8412382ff06664a0c530ca6114cd37161be81490c6a005c1ad8ced1b89246e31d8635002e007448d8149070e4fbc1cf86eb03b609b41dc80c319da2b0a530c7c914c14fbe48d92a913dd285631a862d078a005c00783c314294f263088d369aa3176c85c49ef8fea251e51e93be9237293c2ad863b0c6a246c4a387f50b9228f453087c914ce0e243758a2d0bde181c45887f310ee191c0ed891b001e00740538a1b012218546b883690d8e4f244f74947949e28b400b801d0c1a030c85c8947016e18446a84a158d5a28529f1c37f077143e605b9308949f129c3fa8017003a28f45308a2d0f92299c0618947016e05dc4a384a70fea28f40108017253243e42fe8127149e046c7b14b9f84da2e7a9f0c63b0c5a0f1c1e18be1092e12649e8c5e50db54f261368218a77f27bc3e78a609b7f17246df463f86f218fa9dec30f207528f62ff93bd09a2007400b80c317024f444a385f1004227bc516839f016e52940938a4f0ad2046c67f8f63236616444578a3d0b86181a9dec01d002e030c5c093d1128e00844f78a2d073e02dca528127149e4ede08d8f60a6fb472c1ac83530f861e2c3db537787864ddc76084171d554dde1e283c322d22e4c8c05343a49203d4948514986f20cac95d51018fca22d43034f1b84c206ea78ac351257536fe303888329952666405860692af05242f391ca8bbf177c291463f86560ee2274c32522910b5e914845f017e12dca0642118a26059a060c0c1042106ee1cc93c88183007431d864703ce18d43168017001e09c40dd806b05ae13a431f93c7018113a6500838b02920a7c274463f87160524010863f051213a61d7836085af191c138838b25750846a4185e90716052431d862d004218fc36e895709d2059c78a821105ae4c4414488b7873e0d8216bd2bb002e18d43168021001e18fc1d7836105120b5c03580c18d5a258400b801d018226640b24211a9060e2c2f481670422052440f83af244d207e78d83b889d3520c31d862d0dba255c00b8a01071605646df84e927560f141e184cf08a513a631680210c7e144c45b881f09d136fe5008021001e4d0c5054957a90628041c586350c5a0f140108017001e0f0c9db8207076e0ec403581bb1b7e043c4ac85130d5a44045d6845712ad4d0e8808513277a41d4087532182aa513427d530fa9ea046c98b4eef84ba07646ebc0bf1bad3bb61bf92ba8f5f3bc47778eed051e07b43d752ff873e52921e4c3c30792506a96fc38b02cd499e1bc9266a58f17944e5473984fe0e8c96f430984f60c2439c93fea53305242f491caa4cf09fc19282baa28309fc192839b05e93cd6984887f10012e0625f8a2c8d470e8c93344a78d46129c94c85db0c6a18b48a083590b6e0d4c3db93210f851a8e94384a689d32e0410944a7a552440400b800f003a282c5168a670f52246c1bb84a70996450450d80a723ca024497f8946894f4aa448d81450bf60f1400783c3003a184c2eb85d9147a286c05380910972185479a8f3d1e72201c40484e90fe21a8c25380d6a55305242ee90b8a3d709b48f5529987860f1494c8457002e003c0355299a202282a943c5db27bd4a0639987a69333251c05a89989303286c3648980a337073c0e090fea15742ac88f51938bf215425cfc39d255119463288b9ea27b133426885d92171440689e84112201) (ReplayFast.packedGroup 6 0xe945f88263062a0eaa282c3931ddd0cf67008c570ab60cf42c4858f0b2631d46388c5d09ae2bd4a7a85f50236203c3f1853507e631a219ece0118ae31fc4e687cb19020e2c7e083a517e22bd41c983210a0a31c419e8eee8a0b31fc7008c57064218443e58c8115ea2804a41838b0bf617740a485810b1a4a0c289850518ea04a462e833102ce121c08d8c61098640ea45dc8bb01b53806700817318f1380657a85f12396520c50086610bd20df44e6839f228e31fc2bd91531c0246cc45786070b86439463885fd0e2226ba700c9cd1c0237f463a8bf10bfa4d7c939d0bd0f8543962e190e518e1451e1cf86ff294a4f0c4e58c7518e230ac2e180f718d212fc8a351cb95ea32040b98c790b8e17c43e48c7f073e529463a85691c0246cc45791530c0d46ee371926ea31b1d5c3a98642a2f317c46fe4f819f0231a28a9c4bf18d1439663a90e50b3e16742d08af502363804408880f0fca1f8c6348537016e12fc39b84af0dc6255a872c5c9153a171c640838b0af6256463f4eef9b4a31a2492d4ab124a1e0a6e4d0e5177627343e68c8115ea17c41c587cf18fe25646388a010e1a520c33086ff0bd205240b380ef1b9231843528747228e31d470186e30dd23bbc5f851478aba4d426e4cc7108d2372436e86b90d761efc2df8749246943964e687cd19022bd41c587cf18fe256463894831402198436686730c8e0d1c1d28c6117e2117c05f8dc90aad18d60ed824f23b618d41094fb38bf619124c5c51f1316146a701c5fd0f7d380667f80b718d133462f494831402437c6684dc995ea37242fd8c789b9331a425b814708be172c2f585fd18ea135c2ae8607115e46cc41d83451b492cae98b816c8ebb175c2fd861318d21d7462b94f5101e1f8c40887e50fe2046c2fa80b7165631842658c5d0ad60fcc70085a50a692cae63493090dc64d7c5f882631af11d762fd811b0bea2734454839f02e632043e18a9d06ee1cdc05b8cff101a204440787f30fca1f8c30a8e0318c2132c62e433d84c602d41c98811236620cc42783ab12620cf45dd82310dc61d723e0c3850f6d1d763e0875d073e315c1c68389139a2cac3df87370f9e31e42ed87b90d9a044c3ab899318e92cae2fd87cf18f11f061c487b70b56176c63c87c124d61f3c62b47c187121edc2ed8c790bc231c42b885f114022a743da86d30d9a17042d8864718c231a425b8607115e22c48d987f3245205545f88c2b074a1ba46e4475d8ebe27341c48fc118f217c43238c610b8a2cac63885710ce6315c7d987c50f8217f43788c690eba12dc3498607078622bc5f891b324513ece4e683891f8231e463486e30be2191c63085c5096e117c30388af10fe02dc2574b2b939a0e247e08c790be2191c63085e125061ee43668a6116561b8c3748fb318d12cae2f885c50f8a1f042db85fd0d2631a463a84b70ace181c45791b324522fc40ed836104b2496c98c4673871227343238c611f8231e43e78c7f12b25054a528c71165631d436684d70aba1ed4a4186730dfe2a7456c8c2a9f8317ec2ed87c3217a1f12595c9cd165652941a3870d18ea1f0c3e085f50bf61b8c0808c6918f23ece16b8bf09dcf542c9144ad98b9e03e499049938236264a492c891101d0b2e16582c721c91b6e81a82c9203d125636d8ad90d06006c0c2818b001a18bc7e09153228e12544928a291286126405b8a1709723ecc7d484751dcd24961a9933904ee0df405244958312062c00d83610b6205242de88c9092a4e3c4928a168db72b6434186591f821b6a8a9c243073e09d236dc6b9248a0e941fb86590db6454c59587890e1a1f0c08085b723b92cae3db85ab0b621f0c8ee83468db71b6436d820b041a4a6c8ee83470f8616ac595515384160dfc13b514780aa0914922827104ea0dec965513d8c461e446cf4887883613244439380801f01e401d800ea1db29ec83e8498a1bf0e243f494150f721b3432150bd8d161ee435c8112a1731d2c49a509980c24872845c6b90d1a190a80ed28b0a0e1cca7b5c0b708be12e4219440b8bf2102a79bc5f1293a181a799d24d0eb93c3601f8db107de199c3dd4e7f8d7601f4233400f801e46ea6f5c00f298d2eae0078baa9bc3003c6f04b23801e2c8a387c00f0e1d379e00793648d4b003c3524101801e040238ec00f0e39377e007908a9b93003c6ef4dc5801e37226a8c00f1bd5215e00788568ca7003c3294347801e0d1a024c00f009123be00788ee85ab003c16a49af801e26ba5c0c00f29812a16007944e94fb003c9604a67801e4aba530c00f24e522a600788a88227003c0894643801e190a011c00f0045207e1bc881e947b48643188466945b17f43a487be943714449b74a15851a346a505c03907d10be67b582f9036d25c634491ce92c3136c2c0851a82a703d40a9494786b60d4415b4879808a29ec7f18f0c8eab01c435744978dbe198c24b46ab8d560c7418b8b708d572d341908b548c772a1453e4635801e1994477462d801e0124045459980164bea253c00f0eaa04021e4c3c9094e3cf42378f36894f11cc23a9170879346347a1847122f10f1e4488878801f0f1c00787f4878f129c3068609078d003e0078946878f16644b890b8818317ec3df401d8c96426200bc3a30f89003e50d87f5001e25842cc8017003a030c93680c102ed00861cd8020878b))) (q (ReplayFast.packedGroup 6 0x23a41d987ae91e3007c0068109030e061413388f71c6e070471c48b786fa003400d80a506f2061c0c28641076620f47848f1d1e3e070c47a895112ca0a3c62a483d830e06146e7878b9d0e39940e18e748c83003400a806a8c7b003400a801b0292029404543498c7a18dc3e1883d0f7d0a4605a89948443053c0ba40a7814e08841d783b717460a3631e86370dd649ba110c63d0312062c1cf8fb324de290c5d183b5051a0d82053c2210b1217e4053862f002a007c320924105221ccc30990b90e9204943ce92250aa90a4611085f9248216240ba82910c26136c0a485f90c7a18dc00a801b2432132c9e242918b1217e400a801f287e0a442054221935623c44f18175125a046c0a3834913be163c05388b706e21ea42ee85fb2172184c4da8927096a1e2c13d8397101a204440793ff06961fc44238737059e1f0c1d28987016a088406d48f1814e22dc1b88a4b12860c5c1c987832366213c1d5825b04c626541d28ba2916f26cc8e589f51296294c1b2839329ea46cc42783ab04d625921a4c349001a007c273810f0c5e19040538733002a26ac45b89f50e0e01ac72548b7802a007c00d88b7129642e409289d5023228c406180b71e9d22de38388b7030e3fa400a801f217204944948fcf023a0b3449e8749201122de38385cd0c7a18dc1c98925149652943a48e03107b0e94375434981ee26aa170c5d70b1e184a053c0a70c22164c006801500da0b8431b8589081a163c31783ed003e043c0c38185107a26841a480f511fa28043cc8795175a254241ec6110b26003400a806d0c6e1624206858f0c5e0fb407b8a070693390471f84131c850b86053858f0b12164c49d8a35002a18dc206801f0236049c501862f001a0fb400a806d1caa395c20986111cb1029e053896d295e520c500838b029226ac2ed800d003e043c0b98167147227ac4a186ff0bb64a1c18b80f7010e1b1c1c6863d003612d4305848d08ce16fc26a8349276a0b8450b4349907a46cc6d28a2885c3172c1a48a29028e17dc47840a79356003400f81091286241447f80a701e606240c5899f116e348c0ba837f06c20e6c1d782e1137d22de047809112f2191c50840a786de06240c580f9014e35b40ba837f116d029e4cf85db249215d42b18801236605d41bf8a57122217e430980a7002a006c061890d13f9029e0ba863d0c5e06240c284cb0dba084c05383b1051a4772486c18903162432488c189002a062c00d80c31446243605b8da51a7a53ea482c5db0e32147c4c2942e91ff007c00681091356176c31e862f031200540c581850036267c5e8891101ee23fc2ba8563120a24542fc80c3121a184c0ba8d3d09960dfc52b86dd1ac30d841d8821297a34f0c0ba48ff8312062c6b6817506fe0d841cd83af05c223fa4c2cbd113093416265861297df15d49a14bd19baa1c642448520933f003400d80a50c8e2fba4ced1671b49261631e862f12b237541c486dc81673b7c05990b2924f51e44da48f188be4592053c00d0312061400d8175014e0edc10942e182ea4a6447882e1003e0a340c38189002a062c1b0839d024a249c4c281192042069c4a848fb873e4772478c99d05c2007c1468187031200540c58361074a049447888fb023240840d388f4933b007c006929902120b8407981871fce00540928fc502320474166899d127916162fe8584933b1d247fc478b860e0c344cf42e1860e4a641878950851b061c0068015003e052494c810924f204944ce828d124e23f408c8d7b1aee3574164813701ea36346828d83134a0b845e8878f0b2235fc6c08d8508362682146c01f002a49e40928187030a0a346d48d931af6359416682931bb637643c58da0851b061c0c28d61051a35d41638d8e9ac335841638d5c933b007c00a9279024a00340a49299021224a447f899d01e635946ae8135023635b4a8489c2a4f30d640c38015003e062c93c5299801a007c0c5818505720adc390810a92db05241c591dc91ef25b407988f6921b243405b88f0a4f30bd493c82f6a39726cc18b89f493e329a44fa87c913e129a63e687cf14d1454e1819400a28f215c9254e158eae380a703c3a103b609540a4838706c20a141438635012e02740114d439a8638547038e2aa26f12fc5ea50e59cb2390c0988e9aa1470954477824e9f0338145614f35897e2c5a78cd501226e3bbe8b18ea89c0b004400380a69c0341bc55a4dc98ac24ad263cc7a90b9a20e2638cf350c2912c62f984bd07e612c20f1c1e3214519ce6348673062a31e47008c570f9e1f3463f8c810716256463885c3097e3722339c31518f2380462b808715ea0e4c3398c690ebb369425f8e048ce72bd418a8c791c02315c3e68c8104c609a45f88bbb074a19ca282c263256d0cf63a386e92a1d0c5619e8e0118ae273457a8393062a32041c592871f820e945f88263016a3c647c087ec862b0c546158e0118ae2bd41c9833d0a0a31d43ae8c710b9a03dc38389248a0b380462b831518560c5c1b58af507263bbc63f8505294a46cc1d2884f17e2098c1d54eef9c021f2c62b43159c02315c18a87cb18fd0c5657a833d062a31c497c875d18e90c567008c57067a17ec1b58af50726141440791b30fc6213c18a8c750252135c2fa811b0ac6264c29a873707e21efc3e183a517e2098c05a90ab26c23d8a18ac393294a) (q (ReplayFast.packedGroup 6 0x6c4a9895f001a00541d489648037329c00d88f500de005400f80a7064e26d449681250232257c0c3800d002a06140358e4f0382393200dc08b11ea329c05393d9001a062400a801b074a3782045c06f12be09ac037895f04c2261a037c06f012a022c4a840958c82022e03785fd0e920d22037c06f0316025419b82a9066a257c1468187002a06145f0808b27521c2204ac06f0602329c0538327012a24f45298a231386278c1b585f7072e0eac8da927a812b01bc65380a703160c9c18080ef012a4f644888105025e0dac1d5884f10a646cc3fd94f5125224ec08e8563027904be4a58a450ac64c3a04ac9db125a26d42fb8397023e04e2037c637002a47f44af828d030e061449182cb00de1904653895f051a18dc3178187002a007c0c286af0b2642e409789cd24060c2c4f1852d201a070c80f406f851a061c4af8185124618dc31786ad051a062c4af894f28c2409c31b801523fa0b2c653806f0b264434296828d030e257c0c28923129e01bc2c9910d088e11342fd83490c261e242eb809514690b2e4af828d030e061484490d9038644220c5c18b0596125400a801f02490b2e0c5895f051a18dc3178187030a23a416586ad124519064af828d030e06144f5892285970cd417389348317257c1468187030a062c32091bc83170a340c38185031622ac4f587950f1e0af417d82cb014e26d44e489d4915718dc3178eda8317257c1468187030a062c7f7908d21ba40bc0e18e8f221a01bc60d8411088e10ec8988521222e447c27a89df1156249c3c891328317257c1468187030a258c7e98fe503863fac60d88f50f22062a4b1c96314c5306e3cb89ea94c7061414681332019258e1468963145304cc09b902693931f344e449eb8c6e18bc3564963851a258c4d2c1331ca1062e0c58185194e029c2fd8d4f057d258e0c5818500de111c4b186ff052613c429089a513be0afc1c193d892c718dc31786ad051a1e5c099903291f717e48fe449587461252056c189030a02b41bd82150d8e044447d49439cde3b440e28e80892b41e43a58962851b0a44531828d030e00540c2801b13d6250c1db83b511f6257c2db80c3145230e46af926b016e12546aa428d8f9a061c0068015030a1fd414683b7076a23ec0358c3912bd0a3614683a5052200340c48015003623d40538de127b227aa146c275051a306c1488ca78fea298c3e689ea9837061c0c283b707620ed447d85b70f8a257c61c8d5f092a35ba5f0c3a323b923d647a89ea97a304641868df493e30e0492649e789b616042a948e993e223a44f3494f929e3a1a362d3c10d892e8e2f287ba85df5144a4d87be85d30bbc174836097270a14a4c4ad58cd6326a54ec42924b129a60388ce294bb01f4240922c94b70e2ca704a598cb619643d948ab91564cd456a4a4b8d064942472c4bf11c924561cb891482a7173c0a94a3f88422e4a486c5d71219102e2c0840a94730dec7ac43c587360f124b0c5d712c11ce619387389463106c65341638cae058a4aec65b12b9285e1ab8d50942319cc54e4487890e39fa503c6cf1ad5219621a886494070e84676416182920582162c33b058927f60c5934486bb0e1c9e6428186ba0a024fac207298527461899324937f0c4c6f749b38292489a1bac3751a6926ae1cb913a934317f492a81e32319267e2fe918d0f8526562fe898586fe0e7c4bcd27324d525b62e38ba692c7061ca0b495392c6003400a895312cb01ac4a74963830e003400a818512a6071c0e6806b1cc5256e1d28360929f061c0c289219cce070473b42918522306c148892091cb097c05c88e4924325b40bb43158be23482148c92112da0e94490896d0746256c4bc948312c60e2c2ed801f002a04944a7936b074e0c544a1899502320a441318f5f1eba0cc49d7921492c72804490495b924205cc4f54921a7b227ac4cf89790c6e18bc0c480150316006c1bf8965130a0ec41b08b291342184435689631242256c06180b725a926860c4837f0316267c4b283b106c2003400a806b23ca34da4c2c3b712c925f61d082fe92f31f640534965831206141bf82130159254683c8334929f0c8418689d0924f29143e58a3e924b17c493d425d84ba0eaa48ac11f1b9124461c9838f125124362fc85810c2524162b6930e914f15dc4534151811e054247aca630f962972478c3832a2123a65348a590f96296a41ec4bf17c11b6e2f492de859720f416586db204d0b2e16682cb21a920f688982cb20691ebe7c18f9b059a3d72056c39f015908462818490815b00340c480150316006c108837f12da0d84088808b0d8e498c056463d8882112c29042118422062400a818b076623a2108c97d107a18f43d78187030a0844491837d0d8e4ab40378447089a126453186c9142d01be006801500dd23a61b08149255a022a41ec7af0c7a0ecc1be8379001a006c474894f014a23c441e8e1091d30df4006801b042223d405288e891ff069c81048f5830a07c40f78e6491d3061c0c28e1103da399c0e38f0684230df41bc8363001a006c47a89650baa0294a5a8dcf101223a447a85d512a2003400f81850212084231ec189031618f41b048fd839239b247bd07b0392431245bc42120e51ebe08891dd06fa0de41b1800d003e061400d80a5116e190408488f11b9e23d44a88965129e193c2ea80f31012) (ReplayFast.packedGroup 6 0xf1a487c7ff1202243c4ff89f8921f130c50c4907935e05cc483490982e624223ffc8650b0228ec432855b121e26bc48788650b12262444a88090ffe288c53547ff921e262444a87ff10ca156c69080f525de259a690c8951012243c511c647119a25fa4c4c5cf10ca156c4c4490f9446282443285890ab6240448e8907121e109c438888f1392029c48f49c987760f044e4490f9202288c48384bd121d288e0b98a08943f484425549e387820ef41df8a23016e17dc1a289e290cb2194504cc7913d9219643281731202282426189ff897227fa504c0a708d2287c532891907760efc88848659432240450488649a0b0dfc3658094941328242be92ff14bd33b6230808a90cb17e42ec861312020ef44328fb30a8e01d475b4865877633b4682886524d534167568d15234d33b61dd83bd1bda469c8b54a35956a1754a374a1f946a247c2e98a1e93870f041de89c299a333440b64c79920228244a28c791455279e2fc89e68e4f1c9c7344ce394aa15ac5064cd1a4ca14d263cc4bd18f121ce4398426994f101c90e8627000e0faa63ed1f9261a544263cc393144530e6348925898630fa41f38007200d288e05b8a22983702e43eb453392f214ca213c3bb077a109a5c0ca63128913de80d84f8878f11dc1e384f694c717d44da926529e9294e1d2864293d70e9c11049dd8bb6184a4ecc3bb078227562e780f5219249724e1c979113214d24d7c5d507760f0407a90c912d126261dd83c113d5223644b888c920324044a248f382e623ca480c1471202294c4e184b50996029c4ec89dd0bee26bc05b898914460e941a2864313aa0e2c48149c39202270c9434a539202270c94384b50996298c05b80b5141e263452983a5121e2c8e1c5864294c70e4c5118a2a94a70eec1df8f790ba6434a511c3bd077e17dc909816e93ab0f041df85d3107620047bc89ec920324042658a191202132c25a89d5164617443d4814707820efc51185a9072620543c1927b1b4a294a480c9d513862e0448085d727bd24063d4814707820efc60d8901146e245c2e68969100220ec4ebc5f7144924063d4814707820efc2fa811b14c6244c2ea8a851076275c5208801072e42e44804a638bea051c1e083bf0ac631e45314c1b8bba4f7a5f0c05b27512e064e185f90c2617742e085ad121a149c4ea8b8117c217dc4878a21145e294c07a8577062604647004be18f52051c1e083bf107616a4400881524f641e4480c90112d227025c0c5f913aa1ea44e194a50e920e342a9811513ae2c8e2fb8a2a93af051c1e083bf0b5220540b649d59386275452a85f913ae184c48685d90bba291c50f891f01ea17041dd83bf0122319c403887b08f212e451949d793aa29541de84cb143e28cc7b5811920f2275a4eac9c3077a0efc08d85fb13aa184c51984b5016e10ca4eac5f50b82175c5238563136a275444c4a85828e0f041df85f50ada20e4531c8991369298605b890e94a7289483c89bc944727b40b98a22948b1764682436986d23f72511ca23146b17542e8890894471ea40a383c1077e16a442588090fca288c5078c1d121d288e1de83bf237612aa4f1d399109527861e083bd023e14d444e881519b5276e05b8a329387161c2ad83bb0782270c4478a4d0bea26d444e881529ea276c4f080a713c6240c2e789eb81ea13e24f1c5f5136a227440a838b0c860e343c149e193b6161c2c68a4d0ab617d44da889d102a53d405389e093b7161c2c689c3149a156c2fa89b5113a2054a7a89d513b6291c4f085d513bf05cc48949db828e0f041df8c790b9e27dc0b9891e93ab17d44da889d102a051c4bc83450f05272638085cd09ed270e2c685870ab6203444c89c30b3a26d451b85cd0b9e275452a49c38b1a161c2c989c30bee17d451249c3913220342ad8147136a28dc52889c314aa272444a8809014e279492e89d5a4f6245c4e2838b139b0e8c32149c98ab60eec1e084f709f21bfc07a8a01122d270e1dd83c1077e1ea438093f5114526d61e083bd023614d24d7c5f7017e0ef41df84b5095a221440a922893430c6c0a1450186f24aca27ec4fd0b3e14024cfc3850e3641fa4cac995017202d458b4995981202dc56e498782b24ec408748f7a33623da4c2c1fd1b2d0c46080825281bb050418880dc92f30efc1e0883892cb176c3cc87930f6e0d349994963860e0c34618495f80764c6c0854953965e02dc66b4951873e0dfc2f2800c929f14bc295903892970b3429890f4927b32c439091e692770104552492d83b60962494d039208a14ac81e4821852624a23b2c6ef0eca2082494cc7d0325249e0e78192922319340e7869c801b00344bc48f5801a2612474c00d132922e6006899e915700344d0400f801a003a454c00d228d226e006908a90af00348c6471d801a42f2387c00d21bd1a960068cd08c8700347e04641801a381a253c00d094d18de0068dea8c5f00346d74495801a2c8a1a4c00d1fb50d1e006870e859700346f34291801a1a92080c00d02010a36006871c839b003442b418b801a0d1a0c4c00d135d061e0068b80830b0034542412f801a226a089c00d117102b60068a60814f00344544095801a044a045c00d0c85008e0068022809f013c9ab406fa6f21eda00fc04523d10036148828d015a003200dcfd31fca07147f84015838e0734731400d80de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ac0ca89968007293444780030b922a144478567068a046c44785f107820ef4668415781f221c40ab839f12ae22e44548737128a293425689ce82af1574438815724d6255c2d585fd233a525c16586c70d96223c0018a191456347c4bf4195911e17bc1de83bf078d03e644780f90af6223c07c86050c52189c4388157000617241dd83bf08ee0dfc24a8a41092e545436386d30da2260c0ca8a1c892f000c44785c90dfe061c27f89b088ef223c07c86050c02156c314862710e2055c00185c9028a0f041de83bf14d614d43d48809109603bc3f284ab0dc649ac4ab85b30b5617f427c851d0226147a07cc55d10e214cc001888f0b920eec1df849701f2494ca8a85ab0d8e49ac23b86e310ea21fc31040f98c521574313887106fe125451d818701f226b22aec88f0a721f24532453982ae297a299c533145514d65198157111e1f245174533897e223a24bc87102ae223c52f8a190f9229941bf85e50da21ee223cc5e1015a1eca19fc72124cd065643e847682af055c23c8003111e17240a283c1077a0efc4f692ff149a17b424b8737023a065429c8a6511324f0c3f9883914760cfc92444ad911e17b41e083bd0a69125e447847913da4bfc52685ed02ae0ef41df8957128a1b8c4f08cdb1456181450f415788f2000c44785c9028a0f041df88650f521eac1bb84ad0e964c1483c92e725d616d42f586e3107616a44bc8801102a220444c8157010e14cc4f68945145648a430f84b7132e12d450c8a391e9a125c8f14533911e0ca44f2892f0ad226d2256c00308f221941bb87a9111e17240a283c1077e26dc97f89c5137a17b441d8979100222040ab80870aba14cc30284ad016e24aa299c003111e17241df83c1028a4bfc4e285ed107622bc29986070e6e12d425b84bb0c8a26ec4dc85b524fd1576001888f0b920efc1e087a9028a17b441d88af1382157425f860690cb273c4328a64878f48a405f83c690cb1d2c9759079111e000c1e0899f149a27b44d6925327861bfc51d855d15b111e644787cd10c903e6447800302aa03e4402889108f121964328895111e29342b48b80912b52941a68a6512b228ea449c74d0e86022a432c88f000615cc4ec4809800605141e083bf14691c662f087b70f660d3c36886cb039a22a4962810089ff13fc44a880902a91bf627086fc832b000c2ea87a9028a0f041de83bf032913fe00183bb078203e427f4571810e03bc36d44b3862e0e4c4ce43c7a42212ca001c3c700061fd20eec1df03ba4f1229ac11f19b6499429c40038a6a000c2ad85730af615a4489891d122e136c97f8585120615c43e6891e8ae3178438c89cb131514d6001853510ca15c453246a5945a520c346838b145a0a4435c86a490e7215c45c8e03074a25d22b8c3c710e613e42b8817a90e717a4474887090cb14d443294af14c9219600185350af615a4535886514a115c62b9856925fe28da29ac0030a6a15ec2b48949127e4bfc43945358b8e1f243028147078e278c0bd8a2f0ad24bfc51244f989f229442b88a3689f3159c2ae8a4088f30eec1e085c309f10b26905813c8007223c0018a5f112611e448c8003059214d453288658bc6219229ac7cf112611e400182c90bfa227452389f70b8649ac3718a330bde14d244ec893000624642f4886591d22192449c47914990b261648a51078e1f2452442c9911e0b242f887a90b8e051c4bc880d0f9241e493d89d28593223c3e489488007246423c83c70006224c44e82c914924bfc4f442c98f52171c16483c1077e28942f784bf0c0e22bc41d8147127d227652a92ff13ed224e53287cd111f0f1c3fa46219456187e1de83bf0bde12aa001ca4d1402520c1c589590bd2272c0a480030bfa1ffc6d8848f0db6138c91c42c9a5fe27b2001c70d0cc21d7c31083bb0006187c1de8749294a28b41d2889b05aa49148b7916b21e245b439d8d2711ba44e4a1582c903964fea256c3bd077e17bc2564535897e14d2439c7cd125d21964f687cf14bd14d61de83bf220212aa23cc4790236251223cc86508f214d44a24871878e05ea162c2c505a114d61de83c10bda14d444e8815028e298c0b68cdb068a270c2e085c50b8e24640b58871016e2882438c16d073205ac4f680b714660df450087b90e461c444de8a0f131a040436588a890cb0f1c4a083c70bea26d444e881519fe02dc51347ff871617a478686db008606a41f7866314b511e64a283c707820efc0a385f5023626d444e87e3102a05b41a288a30b861fd21e3cc7913da05cc7d98737014e0f1c4808479127e24cc479894d0ad605142ea87a90a6617cc49c453387820ef429944799f661cdc05383c712020f0423c8a5519c6276c9344479878e1ea423c89170baa275c0a383c1077e16a440a880924f637f465494b5138a26444d4897b0b9709b427444799f661cdc2fa87a9028e0f041de83bf023614e444c889d107220542ea8a6119fd109e08d8824878f282443285810ab61ffc48785cb078e284c2138871111e262448443c78b96243c50488650b02156c1e3842710e221dc4ef83bb077e02442e98478878f243c50488650b12156c1e38873112605cc4c4891f13922472439c5cb121e21942ad88728b97243c3ff8a0910ca16042ad890113f228141e3890714190f1e2e58a0910ca156c1dd83c1077e295c78986c70dfe) (ReplayFast.packedGroup 6 0x3bb415882a50e2204044548332854b01a42f480ad24a63bb415884ad01c60a4428a94970cc20e740a4837f063252f43988d050dea01bca878249048e53aca3082ff066500362f4839d292e494c33083b7054a05cc9518b251eb6145400680b719990a9645489fb094d003612d839d0bd20dfc00685eb292e494c0a4840906c2427494292d518ed038e03485e9015a494c64b82910a2a0e7495194970cc21fd40a4837f0352133c7fe86dd00e61b9c35e935b12ae0a94071931905da0bc416d9329058609640818f5b1b5632b4203942322e2462c8a690fb291a3c6473c865728b112b62f4925304da076c25642918bd20a4200cc0ad073e12cc00c80c707fa02b40b980690bd2494c32387f50a2a212c1388ccf1f29006603485e9029202b41bf93c320ea525c3238a010d960064087800903ce0d8498c850584e24f1a259c0c707fa02b40b992a300d217a4267925309661fd428a8ccf1f5d12ce0b992a327861ffc7d48a010e2e17a4a4b907502920dfc2598ffd0dba4d8c35e895725ce5202259d4970e1e187c8fd87471f2601cc4ab8fb5076e195c4fd8af1248a3e847c38fab1f62105c46b40198032038c95544ad8bd20d7223dd257134107ee2f4814906fe525c50086610d9a07ec3d8806f054a1cc218cccdf0a4a33ba118c1b512f902b6034817b015a323c5928ccd072618848d9884f046233cc19089310c8e2f72118c7d90c8e310c2598bdc815b05ec0348c8f095a33046668cf308be12e41188ab301223de42e988070fe61fc443d88510a0a11ec60c86c70bb617ec529935f0f660e141c486e90dce310c5ee80ad063224c466e8341108108c61c585fb14a620241188c18895b323c034817b199a1f646218365164a0e4c6d291b3109e0c5c25683aa846333cc190838b139a2c9463a80b5072204641628169102246cc39b8833109e08c43df489d841a1b6a44cc5ef08be306a3f4c09d00450a463f483a50716052483a82911402520c38687171ffa04046e292e708120a24a7286da85230e2c500922f05221c3444c47e9a82a1c3c3f4889982021d1ca87483b9076096244ac7410201223e1c5907512b2043a43ec31b028121d636986cd011512b62568c8e90e32e741338bdc90cb29a40c5484b9832097c5ee461f8c3e306241dc2f10df231ba404cc1904c6323a3f3c62b25b51f7670292c28fb717c42f78b128a6732c424e43fd8a660ff2300c1f704060d82034c06919e912a616281690e6e20448d980c11066213c118c6e304610b161c9830d023205a4408880f236620cc423884f05890a8603a8bac80d301a406d82a1095218045ee8b25199a159c13483931b4a02dc65588110fe2441229ac4cb0b1a3772150c53500d2036c15084a8895b09ac5ce42a183b60dac1d385fb074a1804999935f0ace42e434587410dce32ac63a808b061a01c436a82a115662fbc66e858f051a0f8c25687a68c8b0e940ed93eb01460e1c0a482a1043618ac6de804103410a860a4838701464fac1b082a1043512a629a806901b617ec9af8cc1199a2c9437180b70bee117c25c8393095118866668da5164914d629a806901b63064300826307220dac2b390b9199a32ac63a80b9097a0c343f343bb87760fb2001c0030fb9186e00187da8c0b527c6b945a9861a36ca29ac06901b618042d485348c031f2c67945a986d6330460c8f790722098c3f98851075642e41868c748a6b0dac5928c19073202d413190b917a22842034c53500d2323a29cd33b024d01a606d86010bb22acc03486050bf649bc7d986e90a72132c309855b0b1a33cc66e896901ea20143fd92ef173914e66558b25199a02dc25e85a9195633cc592839d06f628e413681db060214e40798c43027213a4088812918ea4bdc03a87ad023239822d4cbdd0b523502302c567073a17ec7d993050e6e33346558b2518ea17dc05b84bd077a4a14621825b0c7d16a604785a880d3180455980db00d217649378fb30d16290c9b186bf0c0a132c24d8b25010e193c40091b3183248a466646059f6649bc521919d0baa2c942998c19199a32ac1cc85f7245212f440688170fe6096c65484e9188501a62ec85fb24de3ecc982856705821a2c521940726c61b0435f80690c0a193a034c0c7010e023c042849d17ba4c141cf837b04360bbc03a8cb1008a01a430d8baa8c032acc06d8cc106ee49bc37186011649187e1308b9c8c0b20048d98b250c0a17dc66646059bfa49ec5f64601999a178e2fb80b718e116ce0ec825f03e516a68d680d68acf1764265855d8b264f7a29ccab527664e1a29ac0db02e6323a299c0b5016e301227fc45109f31a446d544ada9de0cb2118d0a704610d161368344827336f479940db82f61fd40bb84ad19ea2c9409c83b70956096c2f88ccd097e02dc94280db18ea1fb4973874b236608fca32816a827312ac2e3839d06fa0ee498883010be231d46668397023249ec25f80b71e6e04e4408857301de1fc466e80d70bc635f2256cb250be230645ce92a11e3512ae3e48cf2892f046479b4477831a39921e3c11918ed0f0601094f307890d2e406880f0696211c9d143bf8712190a1ded44724f50eee00584e4868b0cac57941958e3a226c2a741578bfa136c2f087b30f721c8c1a683531172533c3e240f98cce0f9a001c539128a21c41cf81570dc603e400188b90dce)) (q (ReplayFast.packedGroup 6 0xb5c44c88e90bd22f3c55488e51971226644c825f03b2266c6eb8b0f0f922c324cdccbd0f9232ea44cc99b17a50b5e31282d7062b23a42f4945685af18942fe926b0dc64bfc4bc82d704be0c540ec84c50bfa49ac371907925fe2a141ca889916361f2458c42d794322f5c16b8ace943313143e4857b17b217bc50c4ad982320c4c5954ad399922b063e48cc695572f943e48be2950b2bdc3e48af885af17c416b4a6f8bd223a2535c5c111d22aaa532ca650bd23322532c8e91991298e0498a6e946715cc2bd8c14944317c42bd8a2093970ddc4e5437186ee0dc2361c6c308cd0dc61b88a70935328444c78bba837f06fc2a746c38d860d824c1c3871351021653e8084929714bc4a540cb8196389a25bc4b714651d563aa86b285670acc93a49278c9a249a280c39b0a01239e4c188e6854b25e41524a61885e50da52fc26d15e5296e333901c91bf0c0c46f48b78c9622da52ac5692a2529462e48606949b106c65f434987160d22524c7cf198d291e1c281870f6d28be64384b71915286630388af10fe02e45194a0d8f9e3082232c09304be4ae20f2c46503c9068e0d18041007a1b6a501c111141a317a44ec037113927863b89196913b00d44a38e32892f15cc24b47b38f661e7a1d8ca2500e507ee32383b1290607ec44e49c583ee0664966499793ca27a403549798c4a265c51c826d03b60dec2ff897902ee26a69f580a3135125e62ff81770c4a265c51c89e1143218944cb826d06f60e7451c899f138a278450781db145e541c0eb8979049a0fdc47e8a12933f076c7dc899e938b18944cb839d14722e7c936868f2186228c2ff84cf04da283c4f0837b03b617fc0bb806f05b638ac72c80b714060464634499f83b6267c4e2406fa90617a40374a19a0f20cca4cbc9e1132e191c5208a191425290625f8cd90f92335a51dcc810f9231fa51bc3dd08a9265e31289972929287e50f8c20946b1fec4598606931b263460580b715bd01be0378874946717bca1c4a25aa0a2892517c37b198a0ee24cbd0790c4a27844cb8a0f06f60e7c1dc82570666077c6084a2b873e22e2511c5f10c0e26e445791b310fe49ec51190f917d5289e7b68f97038a3e0a512d0db038a449a511c5f122f249ec5f44a1994320b6a510d27b17e5287e3e48c22932f189437189e10bfe17f41cf90790f861cdc9fb817704b6520c4cb4a1d99ce1f2467442579486095a4cbca1305b628644cb91a90ce602d44564a198be2286478d8c20943317c43e48f1b1845284e5d287c9174d19061368b9f03661902507c111011a28363638d5694131c145904a0581722b024ffc75b078927ee1308c2093f316ac99549f78bfa42da4f6c45908a61974952406d89b627a44f2806c93d300e401a851c93cb015c02d943e837f06fc2a841218a4a05640908b9293bf4bf470289de93c7122c10b49e1a5fe189247bc8f7211a43740e2912c93bf4c6c09248938f4a224c3d349db80e62766a598e9a8eab1d343aa49d7807253da4e9c9d303a2070c87e49d3a29e071487449cfa1a2153a4e5c3711531272613681db06f651148f549c5893e084a3e9c6270fa5270e841855493834c64a0187a2937b052c91046bb8d761b624ddc0b9162126e62f8899922f126de99e928091fb46f44c088fd1cc526d670c81c91c1d26c67f7910d026240ba449c669112526be0ef802308ca02124d6ce8d1cf6072476049a98426086464d499f9f724ea210cc2190cca084a4ced23f0d9d021601185250109265e2628c00932315ec303498d817202d458c447b81ee15cc23d86069313108c75540bf88be02fc2ab498393061f3c3e68cfc9307324c3e48c9492ff314c62783cd189925364bf894d15f925fe05b80b915a525f6228803908b125ee1c091c692f317f436686d31bbe215c92a46218b5a351a091c1230242188237ac7290de925d626d854f00ca4c4a4b3c26304d62d2231bc5e50c6d258e08088aa92b71d6c17d494d816a2fd2263c4bf098e32824a4d403126525160e286e49283052c98f46218c42026c011493fa3ce51ac10d493988b2114c32e83ee9267076c4ad492f8c4e18ac3148289251d24ae02e9204921f02d405b8c0292131afc9b44901921e24044848c58896712cc58f491f94861f1248ec2631841243e480890e9233048c0908022922f1f3466449138be22c1a487c321062e30b2484c31d184d241e1898b58920716b480549018626258a479c27f05fd1b3e36a86cf01151886310802291bb2a9465884568893110c224849891af1c0427d48a3897e131465c487b8f3a0ac43d2484ba47200d422b48418d4e1aa4045480989c2154a3f4ccb12026146a3d9c6270e651ec619687a08ebb533c50346f587c6546a310ca7d27a5187e98a933123c1149604b87e8859f069c16744b38e0e1c0457342db96621f2459742a58bfe00340bb42018026001c087400d815a05cc951800c803345e405a92f2801b01a405685e9292e28043308019001a1b6c0a4837f054a21c430f8201073a01bc1ce810117710a9603480ad003217a4a4b800d0db605cc6d68ccd164a02dc7c992c300aa3a32071c73707790066034800d0db602b42f49497041a1b1c0b987f504b6021c9518b25199a02dc3ae80d906860ce43f7882d03e62f72006c0ad003205640b980690bd2494ca4b8661052212b407186cb001a) (q (ReplayFast.packedGroup 6 0x1a8c1a185b705d1202e2b4880a907b20f45f3480b9016432a41ec625107a17fc56e8a330b8e05dc97f837902922bcc506867295e7306408d8569072e1c6c79b4a33844a308a506c343249920f6506883d0162300241eca1f250628cc56e85ff0bca23a40bb800d023617c460989951812170c0b5880b901620f217cc2f922812bae3608a66941b28345fb41ff83fe07f424c4ae786564982441c88329752b860588c348df718cc66a42898df60a2256fcc4b0f923122517c25f176d241e0838f7e909b12fc05c84ae906b28bc36085008faf097c0ec85ef017212fc96e87d7106a1684426883c9177241c5b84845897e02e445d883c8e3712fc604434b897e30ea112c71b1402515a111c14702320d2c0b4822504462112569d00f23c5246e1c9891a8dfb4b9437e47e78fce1392567c7ad1f152b0613d81a719b6047c5e649db893248f41f18cec934b26947384989931254024e3c34f2885269676981c51d0526264d289891d81269620f84251d5d25ce7608ebf083a3ad24b1c04307d522c6032812691574c8c6f88732914f3a3c4d28e3a90271a2c04547258b6216dc4ed89728e470e5c9ae471d800e042227bd4a91161131615886da827b03cc09e84c509ed1c66192827f29b21ab469986850789131626287f68e23046418988a688f311e438c86cb0da21c4408088a88dfb271ca45849c830f0e141d28725030d11e66ac871908f21c8c37488a88c6f18dc36586d112c6215c38986fc8c6f1794a748d590c6e1c9437488aa83c7204c96e41878e261c74080923b03c606d40c3471d8bca1c740f181cc95431b2c36881cc920b0c84482424786c2091c17f4a6b909e168ca384153862e47340a949db8e3a1f0a0d1c38b0bd2521c0d145e186aa0d6c14190a28aab1554481889b0f71125626d85e082af0e240ab86cd0929235e26b88d68c870e143214953a4de117c2fb8952928309ac4a0451f8bae147a4a9c6e31dcd250618583aa922f073449a4913a832508a410c821080d23d60e687c6916b09fc15f48b1a59e086a44cc33712820cd2410d099104120ee77794dc90431a3498a82528fd7116c34384528c83197c15f460582920e1c49946038e9203022e2d45701620b5c2ff8ad30b8a2c2c3018c61025204643028c350656133c45193bd170d18165858925101e1fec08c8307001a15a40a0460381621714a2b8ad316160df416b85ff06524c44973874b12261b8c03484cf114615a408d8603180208fc51c82fb0b32470c5c383c50336276a301c3991e6e16842e388988bd7404430145c5922e321a28ac31b09ef29ac65444c58b3e1faa236c65510410d0e192874b26224b9c11a86c1145d09768e287ce82a70c5c1b283aa828b0d9c1c8825c81b7036c0a9847108da13da06dc801028a2012058d45701b6189416b88a30bfe133c058800d0ad217142f488f50bd6181c458887729061b1c50085ff162e35c404380930db62b341a184ad0a2a26540638fae81630b5c00685690b8a17a447a85eb1146181c45791b302363cdc1cb80b119fd0dd6077813a816302c41cf9483140219841c581490ce6265414886410dba1af435c935b1076255a06dd4570c4a0b5c06d8b2505b62cc42628343159a15a42f685c50c0e22c443b8d73162d0d0e2b485ed06fa171456384c50c0e22d445987f10ff6180c57a931104b609b458b8d7915b9036e26282d701b6003408d85690be20df40a485c50bfe181c79b88af116218141a191b3105a33fc4a993110e960ca4973825b099e265411a823f0a020bec2cc91c30336276c5d383751681254e67f89530f92432c66c40db8b8a0b5c2ff80db1146046c2b485f10c0e3cdc4578397236619cc67f80b10c822652542cab70f922ae2535c0f320dd299663687c918d523fe08e811b15d511ae08d830f11fd0516448814508d528d651a860294ab1c847ef4a49a33a543a517ca430dd61a3c1e24615864a3dfa19cc3390c29134ea41814906f2493435e88e4872b134c67442cf872a0b3a511c1f7128d2886382939682731a2c09c4991a5a24ba4087487f937a043a167c30f059d180e08e87ce896f03dc52a43c3836a0f0a16bc603096e0b5ca53887e922717bc489487f9492321a3e7c30f0281180e97f84b716162b0483c8c610be249ec40687f314ca25e45358aa9296a2f3a2f0c5e129a6055a270c4e1176912de16b85ff096e17f41d294a703ae1f0c16d86e70dd20d240bb44b792f20b5c2ff85fd074a529c0eb87c30dce1ba425b88e706921f3a25bc2d70bfe228c0eb86e3294e41e45108991096e34a450944b78be217143f687f1236621fc45a927b096e180c3034a2185ae17fca53897913222aaa50cc7e5096d26a6923931093372b343648b30932329bc0bb44b7816e12da4a0c3a1256523962f494831ffa291a3e7c8e5165e1f3c57f48e58be241e44728801236649ec62b87cf18fd239683c88e50be217144a087cf156e263c5f14941954228bc4c848e58be21812355c6ab06364b8a302c8af116246cc3f9927b1351180e2bd8c6a8b3b250401142d785ae30042ce85c1862a18922cec6250bfa49ac371907925fe0b5c4bc859d098a1714511857b1442309460586051761167657087c915bd0b5e31282d70b4217042ce85c50b8e180c2fe926b11d21b8c58788999dce32f216bc62512f24bfc2fe926b0dc6) (ReplayFast.packedGroup 6 0x3bb20eac29917aa44dc0ea4299853212fc0ea4299981233fc1cc825f03c5075640585a1095e221440a90ca81c7170c51080f70591037616d80dd14820a942b485c50be236fc5428a131e36287c51c826d0631037616d839f155616dc542837d01c6003406e8a1281c717c483c85fd01c628ea06ec18d04ce0c6c52085c50bce046c2b4814101ba1fdc3fc87fd010e46cc41f882902ce1e0c86581d501de0d0466b8775053116de2f894bb100246cc93d8a3b20f229042db806884bb047412e45b78ad21362071c0e30f850b3e3d287a70cd2062a12ec25d059d169e20394070c661eca2cfc36519a51556a52835505120d343a48a2d0aaa240c38b87b68b370d3ca7c4305860a0e6456045298a5220e22bdca89152e063453f41d783ae1b9c45c45798bde213227bd30d09ed15ce1bc87188a6f173446b406f870e01ba27ec5cf235d13861a9872485131d0c27040eb81d60a220cac1950f7113ee4c3810c88f7170c23d44c59096043a037c14900dd11b6016846c83d707ac93e81ef170507ae86381eb225d008602f802089571984396429586da063414a42d787b652e214ac3050529089681691250a5a44720c3d063232214b48c2417194c629d4565416f8a06123a010d3c1269e1a2422c40038c4a008414580030bfe0e7452f816f0b8a26cca2b416f94be09b418c817682db0e840d988f2822f167c93440218bfe05ec0b894570042045c97f800d02de05b42e3811b0ad20e5c79b84971d6505c6a2b8021022e4bfc006856902de2e9c0b8816d82da19ca0b8c119124a40443e7416f8bfe1ce4195816d25fe00340948af51e6a15a408e813b958e0c3c81e903b1ca6112c2684117844a008601085c500420a2c0018385022e09fc1d2872526b62394a2b411780420b5c145800328ae239467c8a48804305bc0b8828b000617fc4738a1306f20b6c1db81771a4a027c0c380690ad2046c24b8a3b04fe00845cd873701de045c09d44978ad217ac49241878bfe239c509839d06f248342fe84fb04721f0c51d83610e6e0e5c1878119124a09e4a2e416f8bfe05ec2f283850f6e0a2c0018497250605c42ff83b702ee05bc2cd8075095600340c3814f098905be1c292630516000c2ff817102ee027ca4983b7073a125c36585e5148e4a0c23484ab0b2a00340b78719036a450491d91c30d2237920b7c4110bfe05dc0a7821f025205bc81e90171cb603c445e806b00b6408c7b1905303862cec6da8823094647c482d8b7b0882412a255c28b0c6e000a0b8c28b000605c42ff849711ce0de41ce83b90ad215ec2b98579143a13f429b84ab19ed125e941863719bd05c614580030bfe125c16d88e706f20e741dc84e9060228ec08c8171124913f665987c91969125e24b85ff2506166c0bd817709d2053c03a85c1001a1316094816f1cb5125e14580030bfe05ec0bb8379073a0ee4274814f0602125c94185371b122aac5098069010e29040b7826701b9125e2ff817702f6169c04f828b000622f427492a706f20e741dc84c509fa0b6c5098a41092e40b47c98119016e299227ec28b00060de41ce83b90bfe13f22d3c3790516000c1ce83b909d213142f385ff0b4e498c50086cb14de0ac452385950db6124c3f545a79426290424b8e8c898b12d426282db143a17c42e18607115e46cc4928a3a898b498c500848d0989153e2f687da8a6f2ddc1588db889fb0de41d2926314de280436885950e260ac47ad81010db6543c246849309fd13ee4fb823f13fd125e133867317b62b3489b8397092d10ce2fe85530a9e463c08a83f108ba10ca224c4490d6513664418a5081bb15a406e44d3a9ba20ec8b1917a89773b3c72d85311d6d0dd65a18e8e86871e5415e431983b6260a18ac269168109f601b934683f7332c07a8aac83eb1ca414f8dc48307416c298917e822f17b43fb87fb112e22cc29b859f1482181a05ec5831b72006407f80228033136c5b640038c4a006441e8003017a08942e285ff02ee0e643c1880f0ff6046c2b4811706ea4faa08bc39f15cd02f61cf863f044a17142ff8177017a04fc13840bd873e18fc12d85690d46211458b40198006189441e81830732006405e811b0ad2149c0108737104a167c5208f36804313a4192827f07360de43e18021078216dc2cc8116817b4a0c27480bd28ae07ec2694019800620f431285ff030607d40bb83990f06203c3fd811b0ad2362404380190602050200cc3792576096c00c41f58a4e04a408d85690bfe165406380b51ec5060e0588183017a0b6a0c1c2db2506060a058c0b11615060e29385ff0b2a04a4a2b8569029e031c0b789951ec505be08e8a1082db0de41a14117856e18045cd40bd873e0de42f28725292e20d4550895680070a9400180bb88d202c2001c83d0c4a02f4592806919824a0c1bc92c70bca498c92986c70dfe00345598bdd0b9217fc18c85f119ba333405d8002817b1f3418a40bb8be248a425d899880070dcc0ec8399028e03d44668801100e20148d9882f112205bc0b6927b09fa13ec05d80bd022e169c26c88490faa09f40c1886300062dec01581f48f9b18943e6883c92a3097c96e47cd85ae17f44a892ff12f20e642f88aab292a37f405a81d904be307a18ac62525fe189418a82da837f40540df44978b86125a39ccaff0f9a2cc2351c5c70b862c821a1c739260a)))) (q (q (ReplayFast.packedGroup 6 0x30749848a9085af0b2c06e90b90d4e1aa414b81b90ace0b5c05a80c705b62e1c5c88b6f0972254a16dc261034e3e0c13a8fb30f2249c216bc29715fe2cc4563926f1f66069c42e8789018e26545678f88859703742b390b918ae32045088c6124de0ddc3718c690bc62bd2164c08f1b290b162fd82a5140233e485740dd8d520a5c4b390b90d4e0b141648bf1061603742268c09052e42e45f8830b12ce0e9c13a82cb0fb20a945f3819d08ee2eba165d0b917e20e3c611836b0756213c8d98f7715b9037685c8bf1071e159c2c993df250e177461180dd06d6200a164c391058a1aa414b8967074e09d485c86a70372159c4ca80c71f06069c6348af514220da463042c58d520a5c85c85670bf62e1c5b182c9096a2d245c880b912ce2b1c05f873705890b2635482971692159c5c389670b264f7c94385dd174e2a1c60e8091100e1fc495c8b90852f0a5c14c42a58bb61c3a14cc3a526650a5e44a94a0843b0d3410e4295874a2cfa143c28715c61c0457442878e06282212ec25d13c21dc48af87732345097637f87670ee246643bf916083ab0754649424789164c320a2c855028908d674d80d11c5107ce0f98b990e062d3a0f9c7010e0a2d5a0f1c38714fa149410941d989662cca0eac26917c5068e20386870b4d012e001804a831b158429b416b84c60e446d98d68824f000c3fa411f816e318a08ac15b1379037654a8f79180102c61d2875b048e27da037c39f00de1ba41e1406f83b609b41bd91eb18be2672001c625000602c40378ae4816302c406e864700de2b82058c11501ba02c406e945714de003403785690236312461d8b532196045e80892be822b01bc41e9179236622bc4088833101a1fcc05a839901ba17c409394bb12a22a643718a6f001a255c1a587370ad2045a06ec5ff01ba045413681db147205dc4c185c4822b01bc5a985f1107a0d2c78d40dd80de2b7c97f80690be217fc09385c50ad2045441e834b09b22a642f38b53023e284406e8c3f0b86202c61d40dd86524b9c4d480dd047e04ec2c8807509a2276208ac06f15be4bfc03481270ad217c48bc80b5145e46cc08a88af0dc6255c1a58737022f045c303412780de2eda071d48d0a5e3932059c3030b3d02c6148945680df01bc31240a9900a1fec4d0406f80de02a497f9457001a053c2ff80b30252284407182910c8e265406388a3099e2c5405840e3a8ae053c0598a1100de4bfc054800d01c628e413683190b89038e13d80e315ba2b1c2b4825c81c7063408f40b380de02a497f9457001a17fc19492e70e9626a451c932301662804a4182d501c502ce4ca825b01662cc456e8b170b8e0a62059c569023633fc40787fb10fa25b45a48eb3137102a605480b3024d03664dd8ad6816701bca2b8a010e1a1c5c14880c70516068ca4185e90f564bfc094800d06fa053c1cf83a70ebe28444ca87d101b223b4693878d0f2e230c138923112ae1ebc9b1889b0cde02cc4888fbd12963d9208fc11f072e15a424b896d1e6d049e037945701524bfc00685ed029e28440938b31158e3cd42e385691469049e0549457029e284403792ff001a125c4b6880b172104568bc80b50732078a06cc0c7132a0474a1240a9a8ae01bc05482910a0902a603792e70e960ca456985ff28ae26a412d93050b6a16ac1be92ff001a17b40a4839f0516075411a823f06c2129c17d8285022a1664093801103b226440b380870152036425a82d7098d03660b580d9158e11ec58e40d9816e03620b5cb9108f6332a06cc0d9271a05aa0ecc5ff051a04ec3cf85910cba1344a5c85c483ab17fc13889a8831b12fc38d8eb3060a31a209dc6e7051a21943d040e3a5fe0e7c9e3832905ee083417d82850db6166444740dd86524b9c982874b051a16d43d086fd0b22339205dc057024d01be31280dd01c6191c1cf828b28ae2804a4186d300de02c405d826d03b6181425689fd177102ee06e9457018e038c4bc806f025217fc32384cf1146053c152818d02764eda037c0dd01c6515ca4186cd0da60e7c45480bb03b61ba403740bb81ba038ca2b940f29061b3436988a9059617fc32384cf114628041bf828b26c652f4347896f00e607640ea80ba83b3274c1db8a2483ab031c4ca8fb10ed23ed209dc0b7016a302a071d46d01c6075453b8f3501ba29bc0068af5023a15a4094828b0bfe0ccc09d41d581c651b406e818d17c631fc55b8cd7140237dc37f880d107e0a545d2418d94220c240c68ab3155a23a4a4a8df70bca1b8c4088a1915510636537800c81c751b406e907903aa038c53b8f351402003437f84b7016211e458e40bb81762e22071c0e303aa51b466b8be3031a2ada071c1d520f203741bf839f051617fca2b800d199e038c25f80b7031a076405d8bce81c702ec08d831d197211e40718cca831b41e466780dd0516068c1cf837f0bfe12fc05b81d9099e01cc0c680bb170d076650094830cc241e427084790d962a84398859511520a1c91f8247105616649688faf1b5a1b6a0ead46d03aa29dc5668b2f20f200342b480dd1402520c33086c70dfe0db418e8add162e02c40ec825f0d9622a437187d706820a642d08579110220b441f81f30ae20a5a14cc5691089075683c854f28da03744ca81d5001a2aca0eac39f09c20dfc0ea86e324d6255c2d58759292e025435e92d704e2) (q (ReplayFast.packedGroup 6 0x1eac0f98b970e0e2d5224bc323092d17b608b8b410d922e9a049c1e90126023c55145eb9c1204cc70545e997fe15dc5fd45e7936228a47e181351fd5145603780f30a29179675b8e99026a395a2efc38726fd024e0488093151d17369f4821a8b970c7c1918c928b9304a457683528b8f2a0c5c58b8d16d2135c4ea45c58b2611622d5c6d50b55170e6f8932315e21a34676849a8b8338bc71281c51c450d7e1af8b6e8b6f1afc24d45b18b46106c76445ab87b64b822d3c073279639ea2d1c973084a106475c45a1a54a167e06e93dc8b2b533c439459188724fca1e1c3c3117516161c088b48aff0afc13f83348af70cd44f883368af3253c8a5457188861aca2b4c3a311e9159687781c5069515861a68fd886770cec5e28a3f149d0df696782bf0cc60df22a9c381032e241a29bc31f06460c3c62c446ba27e45442388f3087870c8418f830d16c90e6636c87290cc614821c8c7a10fc21e9a1afcba70f962e92115c22b165d0cee5e28eaf08263ae2115c7cb166107765469289018106161af81dc82d751ac1f48837174504f64469188822f0f0c0b58c8702e62aa47d98737014e3324585811700de33c440088431356318483c90b91982331c2fa811b0279045e0b58c8706f20f0c0b98aa91616029c664839f0bf649ac08b8c0119722e1c05b8dcd179e172c1368c61133e0b2c08c89df0fba388208bcb0b078605ac6438fb3073e087c08b8cc706564bfc85c82c1198231845c3923108d5045e0c280b5078605ac6438fb30e6e17ec93586e3022e22b4630418584c22e1a08bc39920f233043c1811b0ada045c5c3416b878614dc660822b18020e442a98cc706422c2ca7a816b101e0cec1b3836b108e27445e78cc9030a31822a9c22b18020f0c85c8553161508ae29b8cc113d62aa40a483c3074a2c8c664836b0f960a64663873721723184585830d27fe454c48d827900de09a48e0822a8a6f27ac55483c30ac23004a5383a5198e2c8c29b456187862c2c83c855384c631822a8cd0108ad153e1c789408a6f1f2c66441df8bf60d5c0ed81df123e4cca299c407280e1a34060451580de03dc557413d8ada04f2282c4db09c6043a111c223016513862ed87c088f71c848dc436f9a9614021a3d26f0ed63eca115c47b045605cc5e0422b97ba0e4c3c188110fca17d423d90b91776098c5d794a117aa1b8c05b84b126122f242b38bce82ab2a3c0aa855b0b12163c5ee8bdb0236173c28a8b4082ab2a3c1a38bdb02aa2f7463984e082ab0554400836f04560464270d0b9177508ae8d990b9294e2eec5d7827b060e49ec2d1822a868f0a2c2708bdd09b617e42eb87490c0652942c2840b0d1a0d644c594cf068d13862eb8a8f01e617d485c93df17760e5c2b2935d0ad6174c5e484cb179d133e5ed8575179102a607980a9156902ce08c80b314d6237a264d00520d604c48ae44b78c220d4e7298e5b026e38d20ecc28703b108564cd8b0a8333046c08e8af480bf13241a9839d0772132408886c706be052c1a9839d099e280c62f821501423f442af862d0ca6017c25b83450332157c95284d98222134636385b106a61eec68b8f111a3912de62f80a102221b1c1af8353042a052c0a485bb1962042425b85df0c76340a267c14d018613240a494f101191326692824524dd131e31d84bf9aba35b409a8d64896f1c2425b80070c5912de3848aa51a2e34240e48d0a895338ec27a8e8886fb010c1f74303888e00e41f6406f95ca01bc1818174860b02d41cc94b51bf22542037c4a90606029c62589cb24de1b8c7d98a99187602dc2f18c35060a2f9c25b880d0fe6193c04384a9014e312c1be8b531b9a2edc1bd8a3903b601bc10c8297066512de2fb927b219630ac3ad8c428007000c4434233800608ca259c003196d12b6001857e8953000c62244978006311a23dc00317bd11e60018b5088ef000c5d04433800613221e1c00319850df612d826d252a2eda182c003188a49bc3718303014e312c4e58a991876178c61a85d91f661a2c10f922914864d8c40684610d821fcc6a0864f176e021c1bd8533043505461b981508607000c6228173185e0c0c1c58a53139a2f9c6158263861a04641c98263016a12a2181c003188a05cc6178303189242e4615830d0232312c1b58393060a310ca538be704c602d46fa430580060c1461f8c4502e630bc1818c49217230ac1868c4b06d60e4c0b5899317ce1cdc14c4305800631140b98c2f0606312485c8c2b061a312c1b583051886246c1358b52860b000c62285fb0bba163c30984b50292529c3a484db17ce02d42198c3a8607000c6228173185e1f2c62542f785ee0c0c18281c5207e14b48a2436d83a2072c840434ba206433c0e1915e8683528447343198b1a1482185cdab08021142184c06500ae1152182d0e70a5a4082181d155038a43aa17bd09f104e426a16dc0551b810b5e55c87cb156d0b2e0ed937123b504f618e813c859315444718552858b1d5c85040db81ea173c2b184d70bea051c06d4255942e09520dcc57715b1067632c885c81bb42e435386a9052e06e42b3859301ba0b2c3ec82a5014e4a1c1628277166a02ac0ce844d129a031c7b68ee101960b242bd42cb8d520a5c16b8add05ae0b2c06e86a9052e159c5fb926f02e64bfc37180691802308c4ca85f51b76203440887f30fca) (ReplayFast.packedGroup 6 0x1624a5386030fb242e42fe87490ebe0abc15f82b70e3e1e5c42e82ef23620b444eb836b0bda006c2f688f702660e5427792a720510dae7f9812d225e438489a9091223619fc4a242d1a37a17b474942afa94a0d341aa85890c061d240ea93010b3e1e920eac2af0f3a037452541518aea024a059c12719261c1c0598cfd0e122adc2ea8c930f520544037812706d60c3408c8397074a0a6466b87370bee49ec406880f23661fcc423884f29be0b441d5808704f2096c0ea8c5f23811c2664980b319fa049c1b5830d02320e5c1318c210532335c39b85f724f6203c8d98847109e0b441d582790c0a0752131c263024d05460a8870f184102ce05983850e12324a059cc9300de1c3c610891d01651c3e09382990e6e4e2c66b4709824e294c383c26318411c16056949700d11c0e16081ad0b0e16041f346fd8e862022374d0ab0a5a14ac81a46d3a05642ac29791228da30e741b046c38d8616fa2e4c4570582132c0d440b5816a281455d40b5816a02dc5a244b18962024a1a9c38302e90ace1a985c882cf0e0c15981668d971a5403388fa846b08d4743466f81a2388229bc537026e19ba29bce4301a638221a9c53706a519bea6a8ebe874f3a6c1d38e288c9f38ec72180d11c3d18fe50087950bb6296430492a528121efa2ddc26b0b7509a631f8b3904d22d9a31fc26704d62ef219fc0930d560cdc03a833e8be33d540998f5e8b7709845fb42ff8b7616e49c4854905fd17a6a5e92188b930d4c74e81331c79168e75f8e43026639622a9c6950d1206b22a7c33f0125116e4c4845b0125152e57f811b191d148e2e585228a6f04c409a8e448a472dbc1908ba48a3b11cc5e145139d7e04d472c44599eea479c23e883088634f949f6824e87e70fcc04940018866000c44480010861115665480f325210f3643c8216878714dc1e143a7819e384a19fce9b29623a5a19dc0d101a63b8a193c32729fd0b0622c85a301250aee032947a844711ac793846f1e5506b622a833b0125069e2698092834b0f340494177a5fe05ea0a8c27b07260c5c1b2822281270e9c0bb80a70d96153c553809319e232d2049cc3302ee029c582809302a20cac0bb854f154e1b2c65a864f010e2ad4077837912d217ec7d9839f21724bfc93b8747183a3504160863f15da32645e38a230d9e01d44bd893f096e12620a8c54f154e1b2c65a8ab501de0de40bb815118ba09fc1928dfb1f6505461cb8cb30a9e2a9c3658cb506f205dc4b4811906263ecc6a08737178e054493d880f0ff6211c16882d304f206945ba87cf034e17a4499805f173d05462fb8c9e81270de40bb82bb04fe0c9404987210b1e1e843d382b90e9e4942049c093160a0aec94184e9064a09fc1bc86cb0a9e2a9c65981ad0bfe0ae4077851302a22f2c651826d016e031c35992d4835b32cc15d9283012613a4192827f07361b2c2a78aa70a3a0cfc07782b502a22f2c30080750d6613440d6451d807a0814052814d00f6140219fc2bb24ce1c541bc832504fe4c040498b05250613a40bb833f0a46327219fc3250d96153c553898f18ce02445e580ef144617fc19f850116fa081465983231a59024e0bb82bb09d20c9413f839b0bae0de4365854f154e2ad432785f101de021c65992670bfe4c0438a854b01263dd42a9860100ea05342dd814b0046147459b93c88a97153c55386cb0c9e021c0bb8b050a4717ec7d9926f031204043ac8a4b26c2276c308866f25a90aee2a78aa70d960aec0778ab5250632d215dcc5d02ee175c2fd8fb324de172465982bb237224342c084db00da1ca428e885710c2533c18984d9811a0edc68642bb9f6617ec2eb8379265e1c5414186f7057e0aec291943d076e3dd453d80750a961364248454b9f6649bc345839f06f21c5414182bb076e317c2a545c98bae1c84195833f0b1e4bb403a85c88d9705dc0538b05100246cc36886cb19411b4683c8c5d24f617dc65046cb900246cc86580688c6f024494941778a9e05da316d33f269516a61cb8fdc8a9f05cc1d3c3a7190505ce0b98126877f136c9f443a7874e2ff41df8cb30f964f3c9ec8cb516460e8c31643bf874e2ff431b93ce874f153c1df81e923b22c141c98367074e1b4405686cb18ba16a466d46cba79e42e436546d18a9e529c365c7cb1965153e9e783a5074e32d45918174877f2c145e493cf074a0efc65a8ca106d61f2c7bb8cb3236642e44278c5d0a9e2de235fc58f0e420e422d6c5ad285d1a9e742852f1c9d1a8e1878c268cdf02d405b8bf88ca73b9476e852d1dd118ee2cc9296891b3f0c7e480d11e9d05f623a84731ff5024e049896a824b520ca8a8fe102f903962ee93df029242e42fd87d9140252bca41870d099a11fc24685bf0db6039410084e5024a155231bd0b90c5b31741318b0485c7479ca7f42c58712294a0dfc3eb12ee0fa2074c62d05c60b142fe8063037e03a409242c585c618b403185fd058a4d3a316c2e302511896035807500b6114230ac8370cce044c283846107d5181e0e58bb314f6435a17cc27f07360be210ed445043907d6155871503e917fe1bc86148be3433419f45ef80c251ea23cc06f08f233f43838ce68107020c1b045b1a21214b481345a392e6168c2d88eb683e707cc2f78ba8892f046c08e8aee88f31c0c3828ce888ef11e418d831d08ed11e624b84788bdf))) (q (ReplayFast.packedGroup 6 0x199c0d484692852060435c8113212e1cfc30c86ed0d4223bc303402b81be423409b8fd3026a4034070801d00ea111c8478787001e10bc8448675075a21ac45084ad09ce4ac40ad803900ae008c6c88053009a41c47b6807f05d2481200ec07501be0074015843b282100ae00e90890056037c846867d0d02425c838942d28d100ae844810f210e0f4c0398f0908e200ac00e807501be42341d6886723e215dc1e843ad801e0f4c039807507ea0fec25184a100a61cc47b6410f80664f5c1e980df211a04cc7e9815927520fc47e88359000a012c2fc89e4803b421c007807501be423400e8f0917c2422408783ad10d6228425684e709de3f4c1f8c1591bfd0eb600783d300e601d406f908d118e0fd480684a31f7e3db2087c01d1e122f8484480330d0203c4838401da10e003c1e9807300ea037c846802b08e2043c7b68055003a13bc9d58fd2803b0074256410f87a601cc04393ac803b227c1e8400f821e037c1e9800f210a13e480680e920e2149c00283f1003a422433d85ef2125043e27c900d00ea003c8428527085e42241d68128803b112c1e9807300ea421c0878f0907e2422421d801d211d043e1e98527021d13e603a80df211a14b4844843b085e51241e9852709f1003e1e98527000a01cc03a80df211a0fc4844843b085e17bc847908721261e1c09b8671003a3f4c784800f201a13fca2443f187a6149c00280df07e242321e9c07501be423421a90890b16421409b8fd307a614b49f343d381be423403a844d211e162c8428441210e186c62d9071026e0f4c7e9461b80ea037c846844d211e162c84281371fa600d421a90890cea22fc94e83fb009a185e45e8f6c8b1701d421a9089089a037c30b941100ea10d4844861b1fa600d4078907100a61134847867507f621ac4508441210e037c2c5908c8c3701d4226908f086a4224220908701be4234277885910be2284a0886170959162e25684e709da162a30bc0df211a149c2968617075b037c846852b0a5a0eb484b4617a82640322c5d09505624e7a2c1c5f91061112e06f856d21190fc6296924320190eb6173900c8667056431640df875a037c2258e6481bf39941d680df0b0e474c0024181a126128400140df875a037c84484391cc9037e3a1908700e61ccc1f881ad01be00140c083331fa23c22199c733211e11c4199824d212611de250800086671ccc847934910b6032433a90711246014c526875f2842012c10f93d5066506060398743210e1ccc84786750302185c784418181be1d0c39983f1035a043e7e8800481bf0eb42c585830a4e1d0c39983f1035a423c33a908700e61d1c7b6804d1462341c433886f1e1250ac01980f120e206040358c7b0096015c0878477201a3f4c842802f01be0ccc30d82c328a51d1e1d685270e66423c33a8fd11e124d24683885b00a64a7483883f5049a12848494743875a111473243ad875a399239cc04f059a4a321d6c733211e0eb403984210836421ca1b90888e674bd47324731a1260934838472d82b232ba392c00707d91c7619186b30aaa3a7a38dcc5702322bfa2bcc9290af2450c298915a8af314b42bc44bb8ad612ea38cd1d324111896312845a8a731664a7885388173047424b80b915a11c3e53d945f035647ca0ddc4bd03751c261db82b28e0f3ba409a8edc8d4b0afc765469f8582143c0d6436786ce246a34dc3f30ad63eb234cc0750581190e378881282271a2c089464199e615545ce46038b3e2cba09cc1390f890ce61c08d388123024405b84b901ae1fb43f791b30fe60ce46d245fd9e723cf42968f008bdb3c1479d852d1e8116ee7918efd0a5a3c822cfc555158d0d5e2dd8b6e843b0d5c1a6821c838343cc88c81c121591046208869a8b2b104434f457d88224ff21e8c41107a112b620884ac87f710441fd44338822467a1fac41107e9108e20884328127108c04944c38986024a25ec4bd012515d62be809288431084049456b8ad6024a20ec41d0125106e20d8092883310640494417882e024a20ac4150125104e2098092884b109404945558d32024a0b3c14902cd10c690b84308003106c000432784fe0c9a17cc32505f114ce00d85328607197418144e189c2012a2a8c6430095144e3ec804a82a70d940a9420384062712269c31f08f70c5c1868b4a82fb40040be8ef4883f19744b1435980261c72168c5990e5d0a2605693c300d105de05680a700d103967ca94331eb9006e3a492ff003605dc85c85890c06529c1ac82890ace0b449918df101ca1ccc3d8428982ee0d642ee94a5069a0d54a5386030b1242e42fe841f12b22804a41855501ca1a941448717032a1ffc92284e30aa1107e0bb94a70c06162400d8749083e024c06e879d05a222aa20fc1770bfa16241ac85dd0c261044266436b826e0f221acd2ff02e90b460bb94a506b2529c30185fd0e92175c20584db1be2165215fc41f0125006e00d804a855f144c74d41d5a626136c4e7401b8e92162400d887b01ba180c34194a727b5006e00d85fd0b121764309856701261d2497f94a7294a0d541a6827508f60d6430182af0f3a05d403a88f127d623642408b3509a616fc2a488a680371d2497f8589294e52941aa834d04ea0d5c30187d900360abc3ce87a50e3e075442e91b116690abe06e86830d5e1c7c320401b88f652941ab834d06aa) (q (ReplayFast.packedGroup 6 0x940bd4021804205ea02ac2b91f5d00be0c381830a5e14ac82840218096096c057810f074a076c01780550862017419a802080bb03742e24021805e00841e18e9a80ab00bc162804b04b6161c00d8335078653340108fbf055d00be08780af03b6096c1d28718804b132c3ee825e804305ec25a82c50042009402580550b1a01e4961805d005d01562c683d9234a114a017d383056500b60ac82b2804b0094010c25b096a533416280d3009600b40108e0f038e382c4958536804b0eb4012402d809608cc2c983c2804b0344069804b04b6009411983570786164c01680af113a01ac45e80570e0e38140178f63026e05647a7402f826a04c40ac8f56805b0094119804b0786164c06984b5058a00bc29b8e17026a24ac7054025896a096c012855b005a0b14a66802fa6160e42016c0d101a600b419d88bd006a3bc409992a71dfd00b67e893a900ae1cb42f8402581a2034c025802d004a3e8c7e88f2c804b034c2278445087200bc19d8f271e523cbc45e8055093e192c01280351e163bc468c88c123e220642be80f7124d00be21c8445089e03447e8803327523e747cf8fa501e2011c39686750c963e147aa81c9005e04ac2ca402d896a012c12d82c5299a3a749858e3d00fe110c21592cf1b623a7c74c8e671d4200b40e78d192456194203fc4b5058a096ca66930b1c7a012c74b802f00fe3a7c0d6864b278239dca4286770b2a22dc460846f23e22064750857d035603dc0c98e6680ff096c25a94cd058a283c025817b086e3a6403c85930b0e182430680ad1196394c2988ea70d0a367c8ce84670c5d012e12d807506c6097413082c5031e012ca668e9b261a3a5c21084131d3e3dec74c404b82ea0cb4025818f00ea0984162825d070631f41e8826b07a63aac4658e5907e2069403f811916390fc655f811916b50f4e1e8826b04ba130c25e8b7e87a301d412e8261058a012c196818f070631f41e88eab1196130c72a8c4f02322bea1e8c07504ba0984162818f12fe0f444658e5902322bec0d28b1c87a3130c25e8c84831f063c025c3d100960cb21e8c26104ba0d8c03a8e9b098612f4259418f80ea098412e8363031e0cd41c7439191960aca0c7c07504c209741b1818f065a0e3e74d82698986045a0c7c58f00ea0984162825d06c6096c390818f299a3a7456d856b25f202b20c7c7210516163c273826104ba3d440c7890d0159063e130825d00ea15ac1c78ebf0986063c0f48268871f15ac12d94bf1faa4f0485487910975063e3af8ecd1cd619540c7881b10322344460870b0c3a1bbc34e8ecf0f223b221bac56b05d3006c0564261899a09760bd836300ea096c057810f03b60dd430880af0bb209741b480af021e076c12d835d02e909761c786b305d20cd412e80af03c61df461c836900ea09840d3438f815e043c0ed85d904b60e3c1d6861102ea260c1ae8390875b0da4057438f815e043c0ed836300ea096c1bac1751306028ca664369814605d21b1c10f078608cc1b18589015a0ea403a825b1916208425e83f30c223ad21b1c3c300360d8c1d4856f16d605445ac8075015a04740948e5a86c70f0c1ab823306021afa1abc30704d611ea183c35716b20c1c5a6435786361a8a187caff04d62b1a174cba504d6324a163c30f18a1071e0e382c716c50b1612d8d43058a0ba40ba81590c9e0d5c1968235026204dc18a83750b1204a21abc10f015e0e9412d81db05d20b141278b3f27820c546a18d2f02ea05643278131026608d41ba8cc50b261e6c16c81ac85d3012c17443158cde3962174c233065a08d2173c0ab03b63e02162c335078608d212fc25b099602bc087825f04d6322c57f8a9f18ae045c1cb8df71fba20341b1887723b61b1c31b425f821e02bc12f811716c62a1c5638b91071e0da212fc2c504bd0ae67d5852d1ec10986130825b015e1334244821684c3096c53d8cb10e8a3f8c087425f96d229fc55e8b7316b22d9c1bb85a883c7097c13581e284bf322c05b8afe83c72e4405b8ac6830327ec5d2402b80fa00aa0aec03f09164b22089c1e103b60292087c96706ad03a60748baf04ce2d22074c25f04c22d02057c0af04d6099c5e040af862a2dba03fcb5f04d6314a028cc8d04d62e52015c48108cd007674684191d15003e73280df211a01d4007801d088e10bc84790890cea00ac05782c300a2043c03f900d01d20b9c838909700a60fec43588a1114a12b439f84e70dde275c84a407f821e014403a801d085e4224223908f0cea0f4c03980df211a231c099886d1fa623140d490950c921042028c07f00ea0074234842f2112111c847803907a601cc80680510006128c30b40af803a00e406f908d015e3f4c09993d6821f01d400e80df088e5042057c02b00ea0074223908f01be4234057877b0ede42549b69096815f02bc02b9204815f02bc03a801d085e4224223908f0cea003c1e9807301be423480688c710d6228425684e7273d02be0158075003a10bc8448447211e19d41e9807301be423415890950c9201fc80688c710da2314208407f9b6e0072015c0df211a421409a8137201a3f4c02b9205210a00ac06f908d026e3f4c09a900d01c2007403a8447211e1e1c007842f211219d41d6886b114212b427392b102ba056c02b803903c64b44057886d118a229401183cb07a601cc161827f0572) (ReplayFast.packedGroup 6 0x49c0ed82610966163c100858902e6164c09184d3012e0e1c206825b0359103620687d32726476a130c127010a05cc2c9858f09a60e1ca8893eb261a09843c9829884c3049c2c98261060e0aba091c12709a602140b9832d024616242c9812909de4fac27ac26921c913be09380850246164c0b98307065a134c0ed84b304c20aba259c1270b26163c1c384110086028c49f4261824e096e3c782988247048c12d893b024e096c09186b302e6163404b838728c6076c10d83f70681096e093808502461acc2c3812902e602b4183832d04b6134c9f5826121c9048e0938173010a0c1c19684d3012e048c2c682af196212ca091c173010a0c1c19684d3012e048c6588207040a12640c7811682471b8409144d3810a0e1c0a48c7b1292130e14c8126895b4124828841720b9129e7ff904d026645da22bc563209641a427a8fca888f016ca3d42ed888e049a04bc097024d08ce74f8e9d01263a5a0b0c611024d02160938085012f0e1c5294085824e02140b9812b066e0e1ca8880970bba177c0b0891912b505860938387010a54440a481730bba04ac19b86ab12660a1429285fb015a0bb40b082b300ea012c02d82050c2611342614161824e05241c38933050a17ec0ed83a1247e05cc30894a102c213942c6850304660cfa176c12705da24d2130c117097201bc6458261162d1046093858f0b2613da0d3c457034d0bd649d91fb0f4d096617b81d1038640920f9d21b081a069a042c085025742e4093408583b60e841c38173066e02140048007020602740208035043604ac36a80c3094e0962095c6e1066e1f4c355936702472eb40f98ea4810b0e1c0a480d7024e05cc19b8085070e028c1a0819d048a048c1d09333024e028c0a481db07420e1c91f81730d161ef43678d3913b604ac49d8cb10c2201d411981a68247048c4ad419d83b651148ed408582e60cdc0a481db07420e1c91f939308220bd414280d70682049c0b986ab066e0e1c16580851a7224ec658943b12c202b4256858d033a45548ac8f1122ad06760ce903f20823c44821419d8ada046c5974085824e09140b986ab066e081c9d0819d10ba198c4b080ad095a163428680850966016c261c2f706bd12ce5d6835e895b01d426682ae8823049c968873d02e61aac19b83a108221acc25686110a220aba256c12725a2038439e81732726076c0a484ad1f6e22c460780110582069c12c922d0c161422208c12725a2038439e817327260e840ed858d095a303c2088258895b049c1c385dd029217e428287e90b991046093838703b622c446e821b10ba0d5c176860483af0e940eb40158f160054490436d924637cca42401d803a3a3a030c061243d0c56294880c81030c547284079810201e48fb434b88220db41a5447b884a3a320a5c14d0296008a235c419057e3aa2225cd151a26109468b44478c2206b21c8c32b0bf61c84170839101ba1332221ccaf277510ee1cb8d5a83df07bc706443183b6187c127415384f6054a208c56521490fee2eb858d0a22140c28794ac82d327cc0b443f58a1648d2041c0830d850fc678f910b019e3e321ebc6e90da50c1e2698306861f0c3c76143d388fa010c28494d087a31764a1443c5a65a10ca1d6c6830d661abc03883568723163c3d3437d8aea2632018c03107ad0d9e33f873886c73aac75a84151d7d07c60f88e1086bb4e24a03435781820a646f8433b867633a216bc2d7153d0d0e66b87cb19150cee67387cb19190c3e75d84131d61061e4b185090c4e061c008921883ab1f840ea42c58afe0cda15cce4708363902157ce9b1d2e108474f429586420d9a130c3651235097e3cd834284bb501c944939123bd092e2108ec284674a24a0387c684473b4475d841d1d9508762fc93c10d8a464a0f1cecb1d62024c76841c9822e33643648bd48107020c2df41c79d763b2c20a8eb0831f11ac28e8222830f18a41f18466827304e43e1418381ea03dc53840f3956203cc0bdcc4101ea2a6a0b4d14121620f120b3c01b065d04ae6ac80a30c8a16ac0e640fba9b6374206bc1db0742236c43f407f887210dc5d6405d869a4e9a028c5072911012e1d081db1f7100961f98eb6804301440438025009600840bd810f015e076c25a825b061e078c03f805d066a164c07d8e1f01ae38b43f68133236638840b4838d167d03ee9c9805080bb096c08780af03b60094028807f2726017203fc3a524110176010817b015e009408781db04b6184414a82b280a30094025802102f6043c05781db04b60144196835703c6097c71483872a22482401a821c80a3012c010817b021e02bc0ed84cb04b60e047f182130432065c2f081e304be17741ae95111b12184450082ad01f601441be82cb0fa61b6412989af239e018c71494eb026a060c730402582f6043c05781db04b60174196838100fe084c15688f1004901fe010804b02f6132c12d80af021e01741968335141e4b0c2c981db074a0a5c06e8cc50cc60b6a02ec02500fe00840bd810f015e076c12d8f1724b64bc445e805d004205ec08780af03b6096c78b88bd24b64bc42ee838106ba084c6c48611180e059c028824b0256061c73081351d99061e0c18e5b038e39f20c1c13509da3952095ccfb1d3901fe010817b021e02bc0ed825b2832496c97888bd004a0e1ca25805d8c2200b2012c0210096))))) (q (q (q (ReplayFast.packedGroup 6 0x11b47248ca705e2061a014c22d05b630c411682db23ce39bc32685431cbe1504096853b04c20bc429386971192124470d931500523a044a1804f104620640c9828b06ce3b649a085e886cf1d8c1b3422d93e63a040b0860f1d860a642878ed9213238c46488a8d2512397c0968ed7059a1d8c11684a518d609746054187830e47e2307d21d080e189c39242b98572390a306c4251da9182e19b88f30669182626d94e28c0f0874075930c86cf1bbc1b345fb8bf63a3a04ac0fd01290ad62db84fb056a0d622fdce8b083a3a422fcc6310c4e15a490245e18182130c991446b883641321b5ce591caa108472e40e781ce3a420bec36b02f90f9e1f3809d194d0f9e8ea83e714160fa4313822905810afe178821d00d9049e15f812686c70d8c23583631d5a104c75b45dd8d0603022ebc1170972335a2d7c6b30eaa105c4e1441585e216bc0ce407d814a02ac03e857e857f0afc21285d6857f105420c82bf22d9105620a91728bb70bc40ce45d9963a02dc61b4415882a46022ebc127083a024c8b441e5a99e07920a6c0eb029a475a2e6c1170972322a1dfc2f1077d17261158afe8b8b19848fa45b789b6162a2d6c5a70b82033c70c8e0d038a383a2d5c0eb033916a625e8b908b433a5476280d31c390efe10e83be8b2b0bc428344178cb601c43d04127824e45c48b5841b22ed049e093917f082e462a093c4130842461a03cc079024d0e461c881268a6b14d409343d187a2049a1d6c3ad024d0d5e1ab812687f70fec0934593a2ea049a2c7c70f024d16368c981268b17519c09345838b06049a2c4c6cb024d161e2e481268b0347cc093457fa8be049a28fc51f024d15f648b81268af32914093417782ee049a2b7c5ad024d06fe0df812683bb077409345678b42049a170c2e1024d14ce299812682ab055409344b7896e049a2b2c5ab024d077e0ef81268abb2c8c0934347868e049a06ec0dd024d15664ee8126852f0a5c09343198632049a152c2a5024d154e2ae81268a6f159c09340c18182049a298c9cd024d14a652981268a4b2594093451da7be049a286c9e7024d1426a5081268a0b23c409344ff9f66049a205c40b024d13ee4b0812689f34a1c09344f7a372049a277d519024d138e789812689a7301c09344cbaa22049a259c935024d104652b8126881b4cbc093438fa5c2049a053c0a7024d0cfe937812685eb47dc09342f18bf2049a16dc581024d0a662c78126850b163409342618b12049a12dc587024d08762eb81268403164c09341b58bf6049a0d9c4cb024d0676309812682df183c09341218c16049a081c5dd024d03f62ed812681d7176409340e79d1e024c74440e18c12049a06bc1270d1e176447785b7011502764868126812f05bca3540859d1639d402986810361018e09385d90d0649148d586ea80834ccc093402d824e17741c38173010a03840318735008254449f585df0a4a00b41428604805b049c9a7832d0252189c01686110aa60fac2c683ee8083018c070808502e60e1c0a48fb700820cdc04b809d27820c1c075409d870e076c0318149010a0bc404b817300820cdc0708fb7015a4f943558578812f049c0318387010a076c0a4809707420bc44de852501fa182414c4041810a05cc020832d070e076c0a482dc8083018c1c3808502e6076c0a480e7060e0e8491f81b500820bc44de852501fa08f404e82f50435027609382a5013a022c4d781030339027632c86610f450106093817301ce0c1c0ed858f0b2612cc093808501c227cc2ee838700c61cd40ed814901ae0274020821b0c2224dc0d640e7824e17741c380630e6a02140ed80e70b1e164c2598121269e18442a94121824e0e842ee838700c61cd404281db029226f406b85250082086c3088937055d039e07080631f6e0e1c0b980ad010a076c0a493e501ce15e2075c0ad04c215e2031c063010a06cc04bc38702920b6a031c12702e602140d98307065a01640318067070e076ca8893eb012e3a6430890e501d6164c20884131d2d03ae093808500c605cc0d9832d00b24fac1c39511012e1844872830700ce3a6400380eb0242106ca208e9e8243049c075808500b24fac031817303660cb41c39511012e16343ff825a81d7049c042805900c605cc0d9832d070e544404b861100ce0cfc0d6863f04b50386093808502e60e1c2ee80e12a224fac2ef80f101d604840d98063065a025c2c385890c2206fc19f4121824e03ac292812109c64d3c10e86270d12184438140eba782019c09040e1824e0214070800700ce018c10085050b02464a070c12701c217e404283870292149407580fd0533493c92a419da7e21e8207ec38703b6067408184fa81d7076c073c69305e24d3a070c085070e0524005801309c603f407080e7024e17e434986950ab1039e06b934e812f4e4c1594085824e02140b9838f0662025c26983870292039c14c82b281cf049c04b8085025217e430280eb0252039c35b9206871f006c109c0850252084c04b84d3070e052415982db824e0a6614c8261a91e24ca109c08502e60cb2091c2db2585025e093861109a6025c042817304262404198812327d60e3c12dc127066224042c380ad0252394c08e811b11fe01dc3e58af8824702140b982130662240409184d327265332109c12304c2096c0ed83870146084c020819c84b7) (ReplayFast.packedGroup 6 0xfc292820104c207740bd83cf02c2080401f879b035a0a64a35804323de084413080e100160584100803f0f3606b402182b90532479c3cc87930a2a528c020400b8016177c3f3923682f70f3c130817b02c200fc3cd8069040200a43cc823319b21eb4163ced31d8a106c75e425f955a332c66c81a386ee4d0a0bdc2010a6500fe0b08261040205eca86803f034602b41e7854f0256097c186831f04662d7212fc17b04c204ac100803f2a1a0f3c2a781a3015a097c11982c684bf08cc5b4417b807e08040bd8533035905ee12f803f040209842c8818702f5097e130812b0327066463a8119164905ee25683670662411a01fc20105320d740b0803f141647548fc817b0495030e836841b20c100fe100807506ba058401f820102fe0a640d182610186064c12f82330159097e1e5855b19160c7c2e3419386ba058401f820104c2038414c91e70346027c1c1817b015a20dc19394e70f8a08cc24b819281870d740b0803f040205fc0d18261015a030c18b806e818708cc645403f84020a640b0803f0186534201fc299060605ec85f81610402534401f91e704be1e3c0d181750996166c18383a686bb098414c82010c1d068e100826105320f4430783e9079e0d740b0820103460daa1f4c3d104c20804a8641a3879e0d740b082010532068c27185130f2a0abc09883e921ca38fc2108e4687d305cc08641a384c201a40cc820104c20f4414c816903450f461e7816107d20f440d643e987a2080414c91e7079e0d740b0824b22fa05cc1e9c10d25620de485d40c3800e030a1e8c78f09fd0f3e100807486cf1084209905486bb0984147c12b025105ee130859904020a64a68828e81ef37c419f40f382f60a2c07b80f2866311ac256423387e612f40b08eb48127396c72a80931cb901b617887a50f4e1d343a8917d05664bf430a401985b6116c0d985b7003201b41ac817320f22404198823286ab02bc073406d85b616dc0d392190d2214341fc82f10bf1006627d871509b60b6c10e83cf01fe1bd400c82f1036601b435981a7061e16fc1a2cd171a2a024c687430f88c2118c04584050045075616d82f103a9036648780d885c7031c16c837b073a017c13681db17721a0c17184eb150203741fb42e383b609b41ce834514be0fdc66242d9818e50644e4826d23d61b1c1ce8da714bd058e59691ed02c50b36178825b03390af636784ee852750a48ca8d42851f05840c3424b857205fc87281311cba106c72b40c3818650641f440c3a8324b0c061946b07a108a613b892d04e9061e0c39079030e04ac0f1c12d0b2d061e09481e3030e1514130812d09fe01040ba833506aa0d3426582e31435084624194a883c704b40c3803f07da18ac29e930d090a181c09485451bd2463a0c3d25f192206b2096c299050a1acc142816100ea04b40d682db03b904b6287828500ea0a640c38161025a078c1db82111d823b4c74f84bd0ef2335a108c28505b601d4288818702c203840f183b70422143c27185030532092c11484bd272a16a2114cec51a26123c114424b84d24c9c76282299e2200a2108c3e50b3213d20f1c28500ea058409682db053208441f2803f0b3209a40f180f91cb108461428075030e038409681730a1e0a6411482d900521344281821d0b7e0844a1a4229850a01d40c3816101c204b428784e30532168404681e31e2200a404b932683c73b0474880d31c31064e72c8e5d08364a2472b418782c2064c288850f053205d49f58a7b030e0cdc1c182c4830f064c288817527d629ec096850f050a01d414c82db057a1aac0c341c7836a04e20dfd4cf0af9064e288850f050a0a647ba8193066e0d4c162419387f604b4142807505321aac16d818783ba05fe74d8e9908363a7a096c28505321974358817f0bb903e6320811b0c05013e5ec8bd70f962efa018c6e108f2392a014c02900620c3c0278ebb1d86106476590bf01f20a643cd879523ce3a8415e8ed91cde0a3c03740f98d66013e01880291d763b0c20d8ed0806300a475d8161038e088c765803101f21d7c3cb87911db204b402786ef0cfa14ac8f394d11cde010c32a8e4909e20a4c38588cf26e61cea07cc02902c21acc111404f843a04b4205852b0e0900c675081611d9600a411181c7119204dc724812107a6107a014c029079600c40f18161006200a41258ed08063543434390d100520f2c07c818702de00c435984cd009e1272018d22301f200448688e5f1d9600c49c181331c9100c607c80290d0e54340c3816f21a2397c98a88c908d212043599389025a494474082cd0cfe3b2c737865703263b643b284ed11aa47c401841938f2e04d475041878d4a3b0a07cd50d04c21aca038c5330d65013e13082f10dfa1184a5b8071011500a60148eb11da21974343804f04520faa027c0eb0cba2324a86922305e2001c1f682db0b0611f40ce402991923ac40148ecb084a3b0c0278ed922fa392407c80eb08fa08b4096819305e216fc2a481331cbd03e633380f907d600240038ca7147a1652027c0291d96109476188c9009e04b4260822d0d22501c0c39219000e06fa116c0eb08fa0d72027c0291d961094761869711921bbc02780eb08fa4c5474081930a4e0bc422c85bf128615241b38e5e83271c149c8852f1cbd013e0148ecb0ef61a5c4648f751cde30c427393151286)) (q (ReplayFast.packedGroup 6 0x10e412d91fd27da02c49f280e303fe2e7c44c40e38cca0e3c0d9800b0cd2083c3da8535168e0ab4a788173015e09dc74a84a9067502c600381b300fa018403b808b0cca0e3c049825b27da47f421c820f0afe118c2de8d670162079c5a3800b29e205cc9268334816301c421040938616102a03bc0eb00ed01f60d980eb0d0e10b432f808b00ef11848d581ab0b0101962da857880c3368c0328061000d01960328007087210ac12d93e5290a01c413b4065800e06cc03284390856096c9f2948500e2163c2da8173003219940c44019836600641c74071840e08141c740659b4601860d9845b15160f6c1ee94851aa62554022cf4d0af1001e0498007067d006601e807c800f024c0308fd7000e011494483f900ca01dc0b982b5195e0aca003c093076e024c00c800707f20cfa00cc09300c23f5c0388019262a0ebc21880c70841006603080931fae01c402293150336067ca49832b0c4e05cc2039219003253c424c816101ce1ad4a76409380c201c402293151fae02c40718093151a324417d83c3018b05841574093808a01c403080b1018a038c98a8fd7290a352c04982770c8e075c1a08357074a41e4101801307f103160718fd70189038e98a8fd7290a03ac0058277040e081424e846101c6501c3d240e38016224a058c5330161032e9f58174816301847eb8071008a02c4062d4072512078ca87809281630bc419a8337016215240a68175013e2462058c061066e0a9c14d83351fae01c402280c5068a02c404940c5866a3f5c00c9315151a032c0b080c7018a05944c68555135a034474840c593ea09ba030c071262a14cc0308a8d1922038c06282a081c7018403bca8d09fd018602280710a6601dc98a80eb00ea269c5d6845b01c60edc0738061271213fa030d315090201844da80cd0b81038e02280710a6601dc98a89a7175a024c261845b01d61a449c4846108fe022c336875b065e0a7c15583a512664cdc1aa40cb8742182a049c275021e039a03bc1e321324fcc98a85c127225234049837d0aea097403b40c5866a0e8c30540459602298498a80cb008a1a3420f80c501c62eb40b383b701d6126c98a8bad134e4a242e1841504ee08e4005857a82cf29849c29315134e4a2417880eb0b7e14fc2b740e38cd6479c6a989da818b0fe4003928905e2298498a80c509a611646a591e915aa13da062c48b07f201949448a61262a269c5d6822d27720edc69c8381138e059a022c0cb14c24c540758299091201140b0948d018a501c9c8870507961a9c0e280e31ce5031698a8a61134e0584a468bad0916122423e80eb05e24ee42b083b7045234e41a78a9d0c4e160c2df83ed05fe2eb41968bad12f60e040ed8d39018a0cac1be85c0808b0a6423e84d30cd60114658819f025a281c045869102d20bc42c189751a7505a6096848914c203ac9c8870507c605a42b581991cb50f8e2458d8902e90a6607580c1048f501c54685da8197298498a80cb0d8e1224241866305fa091c0228cb1033e479c39386cf025a160c34883e7272201a414c89ac848f4c5453080eb237a260420c84131cd9032e5309315048e032c4d688fd262a2984a4280eb008a479c8f48ad5025a13dc1f3940727220a6438240cb8196298498a948523420f8c269804523d22b5443c84f7213210864ca816487c7032c8d0847d14c24c544d3821707c6208412982f1106250641f643e381d246f2065d31514c2189c335866724b2269c0658253061e08b40b095030f3a0df2187c4212379091e98a8a612662059418783e30cd6269c8de8247084303442d34247848e08b410b84ff015d0c3e1fc800700264a241788a6107da0c3c41882db08964684046441f8cc6226a20cca61001604b42cb91e7134e14fa209c3e7084a26b21f3d4ed07ce44b2205d3a908b5101620281d383a6003c0e88e90880b399c74f81cf1d0d0fee2ba814087d7417431d8ec0873317d405b90cb24d220442d2947486c7114c1b142e3a5860b8ca7842c9914e168c06982c886bb08741ae42818016039210cc32b229209c414b84cd0d523dca015c1b502061f4c36f885d0d724d8c0ef83870c0a0864015802d27260e6414043e99b0e2cc21f3c47b1d1d0f4607591fd0116004c230929e879f198432143cda22a14b481443cba91a39742978ed4878f18e49ac436b892e319214ac7cb052a2c6a1b3c5d308a90c9e657832686bb04b40ce4343836611040d482b28663002c00d85330d3605da193d20504c10afe16d82be863f0584716431788b60f9c160430d821e0f34057430381ea29e203bc077078e2c9a112cef308de3be2072c1b52482067202acd4301ca10bc02a85fd01a2194a02ac0cd01a60152072cd43085e08942dd80cf01c90b262f58e168573155476442998c1a10942978e5c84c30bc41644233881e069a108c5d50ba632f206dc4b504d2036c0ee80fd014e13e42a9828504b6335c6658ccd02ea0e2c2988b17122a31a2100c00b0ab107ee0a780a702e9077625c811681b7077408b84b904d212d466c8b17155a1ea40fd806901b6332c10e82850a3907ee08b84b919b207745568377162e12d400d907919ae027463487111995077608b84b9096a09a40b985cd19b2040c3e585530bad063666c8ccb03f62ab466b8969289a06320bdc34319b103ce26e86f10a3d00fe3d680f28017) (q (ReplayFast.packedGroup 6 0x191ca10807f00b2545c0db849f275651542c2800527d626540018479039e3eea019c001003201d400f844501c2508403f827504e20edc0388005006612642b28188806709c403881e9284211a401980f1132a3dbc18d81d10386024a022cf991f1e3e4c23b8f908073002c0f1401f80ea113c02740198032096c03a401985e201fc2d5400180fe03ac03a82cd0002011400c823f067d0066022839d000209b403f801f00ea111401c844f025a002c00c80470932160487685b508c20cfc0538239076a358c09c847906950116000804b000201d400f844500fe12642c085b502ea09dc0008d2b00fe01d42228039025a002c00c81db0d9e1b5c105802d28aa539c09c401f800201d403f801f1e1e011402e80650b01017628b84ee80970da413b40459e1e000403a826d00ca012a00fc00118f602ec00c807500fe001c228897d01e201141368a7b003e05da022c0070002006463d80bb00fe01d4228897d01e20f6c056801f1a56354c0224019803201d4027c1b50af1006600083b70031012e17a804782e6207201cc5bd1a6215fa00cc0012606002c19b8d990669002607582cc8003000401c807501e222f41ed8310800301d403080008007145423c8ff4800301d4000800700fe01f4228825b0012011c00181cf000a41f40b98018808f0e740ed926d06f63ee49d48634800731ec05d8267000621c4566811b1ec9000e1ce80d1019a000c79f400980ea001c03f807d08a2096c63d8001017604b40049121224e3e5c81884a306d613a49cf81730a2a3fc2004c001067e001c03e807f00ea114412d800100120e74023837f09c6191c1dc8b0305aa05cc00283b1144e20740e280cf1e39011e03f800700020e7403e807508a2002c096825b0012400c0c88c7b09ca03ac0da84ff020216fc1e7840d0cca121c2748005038a0744023942d07e1011e23c90e280130e7403f8499000700cc9d48fb902e6044a000c075000e01fc03e845104b604b40058469001212642bf808700663f449d4845d01e20174023830900ce0e84025824f015e14c41ad8fa7272600041d891272252157c788912a800302b400091211f2e128c0278cd7052a322a000c0ad000240ac2a5811b04550006001800109463e3a000c0010be6128c19d8f531a92351406a84d709e620e43f74067866a0f0c010910f220e44247c6910b09460002004c07500c2001c03e807f00ea1144005800901320174129809b066a09fc033806b04fa1984080406780fe01d4003807d08a2096c004800b01360cd41d0824f03b641f400283b104a61ae404c8469061205b41e780af00ee019c5138b2d10b64a740678f2114623c9204dc00904a601f449186650201026619b836c801301d4003807f00fa114400580eb00b24ea40048099066e1aac058809b06a2428c36a80af07e1026e0758059013502c61a6809b8e6a05d204cc0f1013e05d2004c0f100124652033c0670381024e0b190f280fb01fc787807c80ff06cc03a407d80fe040403e825312e21a241d0825480fb3f442c085b500fa01d203fc0750cb227e403ec44f0af101e60da8537171d018603c91b6807b094c1d0825106b607848e88230803f0bdc00f81d1039641ec77d9076803f007c12c81c321fe14b487b401fa18a42d42969018800f001c03e803d00c2007c03f8a61085606cc2bc82f10b124fb42d6407f8d221a34060407d800e00f4030801f03660bd494d85b500fa15e434a800b087201fc04d8335066e367447e407d800e00f41c78061003e1b3c03e8093087201fc04d80e28127019417a407d836603ac16693e480cf071486b40618d0e10b417a838f08c221049b3403d800e007c01e807d012602c413b806104b64f9447e4061800e06cc03e801f007a024c058845b090a372c07580e327ca019c6b38061258602640ba40e384ee02bc8de40b1836610bc21c80330c49024e5f080070a6e001c03e801f0126096c9f280a1975a026e1db88fc812701f401e801f000e06cc22d83d907b6124c208872b0366116c249841101d605cca788579059a16248ff80690a7226944a18f11079501f6003868700fa14dc356407d886e10b40d9865909dd01dea78815902be0b1201ec007036600f403b8687086e0af203bcbe1007a007c00381b308b6096c9f28bad134e002c47e83b703f2082444c8274807b298400f8007085a03ac050809b07b6121403093e5134e0f6401e8403036a0f4201eca61003e001c21680eb0366028404d848500c24f945d680a30046496c2e09307061d007e00380eb007a0f7453d8093090a026c00f806185e210042ce401f807a29ec04981fd000e01f4030801f19620a9c56a83dd151601dc9f680cb24ce0cac5cf834680ef026c9f584031a7601dc5d54093807a29ec00383db036602c41ff8403012502c6075808b0d9e0bca049c03d000e01f403083dd085647f469d81b3008a29ec56a8cb1237e4fac03bc3af02e900f6003807d00c206cc0498403007a127c22d403d8c4e0ffc201803d0356326c348868d036601dc00580b11606038c2718b8481c7002c17a85b50c4e15a419a40b183560bd423185b90d8e0bf427f8337066a065c8df82df283a008a01ecc9b03660e3c2bf8621007a012423181a1033e008c14d898501da0b7c0944093800e06cc03b807d00c2022c332838f0afe083c2de80930016) (ReplayFast.packedGroup 6 0x9dc1ea8d3880e301041a7834d266e00f60d38489007901ae0638533003e002c03a81a7099a122ca7583b700d501b624489e280d709d408785fa80cf133418b401f8f22007a032c12b0659018e05594f105e200ec47084db029a02f2030d02b28c23fb202ec47308e2413a029c6090b19005e0da801680a3116c2238450809b0a142b79200807700eca7e80a48097516c67f4047808e41e40254047808e012e191831316c5011e0268047009501363af804707461544191835e80971d7c3554047814e0c8c03487850eda011c0da8017096a1b8c56383991721011e19187790eda2b1c05380690bea046c0b981b5150e011c1ae8b94808f04f427e404580863d8c7d181311ead010e2f88137026a3d3a014c1a70582048410e8041005211f42664029a516199c2df85070775009601480ad01d60b0400a804108fa16fc39b84d5004a322c58b8393084d010668b8d11083a3452014c0150082010c0b080e10016165c10e850f0a0602b40ba8149140216fc2e4811b0052198c24786ba805300a431d905e80870104070800b0b2e005428780ad02ea09a40a48a0107ca025c2e48029023618ec835841b20ad01060b0800b0b2e005428786c7024a17240208f11058e010c20d80ad0c76046c82c40438016165c00a850f02c21b1c09280411e220b1c2e49183015a18ec08d80c28083002c2cb80150a1e1b1c09281610082002c2e480ad02360faa020c00b0b2e005428786c7024a12f40bd4015802a01d40d340318de2103200ac1610072049a003c11706ce01ba002c0ad09c601a2001c00303da07c2001c1ef001d0006001804f000200140ba4001800600140008007002a00c40d3848909160104269804304ea09dc19c802c808700540008003000e00c40d3848b0912001401e4041802a000400180070062069c2458489000a007401ec30d0bf500c63f0801f875a030200ec27504ee04fc0164015800a000c000800706c60b0400e94d100864fac13b8014803b0004001800705820d8c32e86af0d1200140ea801504ea09dc09f8212802b0004001800705820d8c32e86af0d120eb43f08005003a008401e810e800b0014001804e801306cc0044005800a1f8427f40058006000400380eb0582069c0d9847d091205cc2088005002a1c142b58eb71a2a0fcc58b8aad19b2046c054951d1cb601bc390812111d5005600180050002001c0d382c1091612240d9847d05e2005419583b7196217ec7ea808d042e099c41884ce802b01b43d3893d134500160008003000e069c16084890822122c0b9801f002a47ac0008003000e0b040d984b5000a155467e8ab717c6099c584401f8002000c00381a7058212240d980eb0e0a15ac75b8ec907e64e5200ac0010006001c0d382c1091210440d980050aaa060466b8c21165e17dc0dd400585e2069c1608489036600a423e8ec91a2e160c2ba815100a233ac3d68ed280070004003801505da058400a80010006001400f803113de29ec65881f7064a0dba018c003003e0e6c002803107b60054000804105d60b9419f81cd01ae0ed43608d5313460d82020c4ff0005001600080150062000c0038a37000a01040968b3d01d603840b994e3091e124414940418002005400180050082101400f82e509fd007e005803104b6007c00140418006002c096803104b60f6c53d8cb10c8e1cac933801e800b000400a803104b6000c00588fd290a32c4192801e800700c400a800b00020014020800311fa032c53d4003801600c40018335280a0f6c697924b14ce1b0419a833706a60b72020c00b0062000c19a83370002005400283db167a326c15488fd05ba5014575924a8063000400a812d23ce010402384050016011404480070062074c2ad8173097a097c208816b092650646a14047982e01ca022c015000e0004020812d23ce1014018800b064a4dd416384e308f1010600a8001000e061c0968031076e05cc1258033a3ce45f41e940318072002c83c83c3066a05fa00ac00b0d6615c400c8003066a0e8c03c8659002a0b94259401f881a13fa00cc00b0d66096c096800109fe103434294090ae64d9c271801902e6518c28a80308033002c2244015836627e40038001035a001400c801500c6000c00b8334803316f40d7857e802b06cc002800100060cdc19a83a104fe470400381ad002a12646e1821f06c60b0c23480af01be3a24596885b0192021200ac003066a000400281b3000e06b432c83f726ce188c01e400580060cd400283368007172c001400584ea09dc69788da8007000c1618001000e06cc74d8e99000a3a8c00c84a11d0e09ac64540059d323a6c0028015049a08d200ad485263a0052002c275048a08fc10f80051c5239dc2518681078a06c2001c00304ea09dc00f81b30002001c4f6825b048608fc0198bad0ace367c0204033840a1594080401f878600040038e9900060f0c000801984ea06cc2348e9b1d46128433c8005086621a44458422800b014c0268e77047a38a2001c3c300423a1c000c07f01d6147400f801900ea000403f800701d611a4096844518f6508405d84e501c200cc00180fb132a03a47cb8f5d008a064c6f881be8007000400c801f001604b403a80e10066000c63d84e5284201fc075899515261d740028175021e148c05193eb144e0fc42b28c9a800b0cfc52184fe8007)))) (q (q (ReplayFast.packedGroup 6 0x149c0228003052e130c284807d00aa04bc00a408b8116007c174408b815a01a40458b2f02e60cfc37184ff0ea633f455b837719ae178c08b8001174902b6053808b815a2cbc059907918fd0106067804080cf007c0ba402389b6087403384010116032401140cf8882430200dc01b051d032e0da835c804b06d401240c9836a0792041c1b5010502fe0da80be818706d44ba40bd836a0bba05dc1b5262502e60da8506816306d41a440af836a4d52054c1b50aad028e0da94ce813f06d42df406787fe1a1c15f8066810306d41c484db05b603f40ab80810c66065470a406382b2018a022c0032a1a501c022409b801607ca04cc11b0171025e16d83be8127002c1674089801604ea026c3d90099021621e834281030b6c24a40558016015203fc01f06e900c600f803080fb002c20b4079851a142203bc01f081901c637983f480d70b6c2db4053843a146a022c00b0f4900fe00587a6806f0e5c0dc402789a2009a017c01f068d00a627b84fb05b60f84214872f00a5007e0da800b02e600a419480030af2006c00f93c30512045c0c9832b060200bc53b81b5001600a40018579003e4f0c0b9832900360a2408b83010656064c0178ab90ba21ea455685f5028e3dac22f80b721960c54025402f8ba600bc01b809118da1c8c61e40378bea307440091b324f6432c6c38c28805f0fa4037401f8052006c1948129003e064c0b980290656043428a8e34803f06d400d800b0052000c2bc832b065231ec00f80fd0822138c1bf870d076e1b1c1d7931909ca0444041401f836a006c0058029000615e4195832902e6045c017833f0dc601dc0da84ff0e8200a41948003003600bc07b81890f1a01a400f844123a6002c0b9832b021a04a422b80d91e9e3da401f8f66805f06d401484ff285a1e3400f8003088211348e9800b0af20cac5cf86df11a619b414b401f836a002c01480030af2036c00d832b065205cc1708201021a01a4094806b003e1e447b8802e805304ac03f801b036a002c014857900e200dc06393c3025605cc27f8a69067e062c06e83910dc61e9c08b8077132a06d410e80451a7e142ca67407780d204741b5811b14e617cc05c8af906e231c2014c4ff00f200dc03b800b0f12501c03a802880f300dc03b8721001605cc26d82bf04c20d641594077803600dc00587a1278604ac03494070ad601d42f283f3092e396a038c037001604ec19f405d894e17b423a84c8806f06d4005807d0f4a1e9c03c857902e600dc65781a92756069c348801b23f900de0da800b00fa1e943d380790af204ac01b82b325fa53dc0444037801601f43d380370e3e017404088ab067d00de0da8037001601e42bc817323920174040807d267a26dc1bc881f128e09c40c4821a806f06d4005807d0f4e19a401b81a100f215e44eb849f00ae22f40408117033e0a8c0b991c900ba4cf40389149073e062430088c908ea26546a6405d836a002c03e87a500f215e4095808500ba0acc0b7812925fa153449c405d82564a9c0da800b00f215e403e87a713ae02140408a390dbe05cc055811702de0f240c78077026e04d402e8224810b06d400580790af228e40ce82190016020403e87a50f4e04ac0b989b70cce0224953809318f6270404240938a2a12fa044c23305650216313812b239e474c0428f1504720cfa042c39d2466093a040c1b5001601f499e87a50f4e01e42bc812b02e610441bf85130e2e020463d91c91be6270404480930dba1af436881b5001601e42bc807d0f4a4cf409587a70e2e020463d8173239210442898df31382022404992a70109024e0da837f01fa0a943a684e5030a3582044c1b50256002c03c857900fa1e943d3871701024a9c28981731652131a042c27101d2179a040c2b3081e4bf41f781a680fb037403cc12b001605cc03c80a700fa110c65792050b5e1f840348d9b097501f6095807d00ff006c094407d801601d4159407980161e943d3812b00f204a4a03801522fa3df41594079801605cc09587a50f4e01d403c82b3064e45f42a381a680f34bf42a68837034d01de0be818e80e3002c03b807900e601c470981351c2d01e609981311e5901de0058f031dfe04dc705807300e301c46ff40739de23bac09a8ef680e306d4170807518f6113452a8ce080db0ac4270406b81b6168a032cf410eea3d1202ac0030f4d00f60058596804b087426d8996803f002c00f82c1050204ac00d83b7067e17bc0c98080803f002c27c801b025601a41408193001615bc001832b076e05cc63d8ce1003e47247e88d8b0a2a123200fcc7b19c2007428a821d13d2162c45e8054803b3f247e180d31dd5000e005801f0a661a6403a801d0656002c299801f034e32c4266848b0912088c1db806d000500761ba801c800705cc195800b0a66007c0d38cb1076e01bc0018072803b00940ba801d001614cc00f8075076e13340d3848b29d500960b98103003a14cc00f800b00ea01040d3806b099a122423e848b0242520ca75803d14b61e7400d8024807b0e0c04f8d8904ee076c49f401d8a66007c03a806b00ca05cc00581a7099a122c01e801d283208dc13b8387127d01960058533003e01d40d3815d00ca0cac6588071099a122403681eb00de01ce0aa8acc80e30edc032c00b0a66007c03a81a702ba010403584cd09120194038803d0482) (q (ReplayFast.packedGroup 6 0x77408b8bf72612119405f86e317821cdc3788875077a3854037800d2506010a00fc00b0006011c00d871b002237dc40787fb07f6211c40887e50fe202dc2fb801f03ba045c22f930901521b8c39b8341077a0b4c5fb806f044e4ae404385051b1203bc01b8044803f000c004800f001a2454022401b8006011c00880b720f22d8400640178012003c021800c8027000c023801107263ddc3e591b3109e24c40098a110036000c0088f7710221f9405b85f720f20e8c00b800d0aba1b8c4828be5261203bc9f581168037014400f85308027000c023839300223ddc8d9884f1262004c028801f0a52098c54a401380060464023839300223ddc8d9884f1262203c42387cb04c6006c5f280130c0a130c13c822e8037000c1318047072600447bb91b3109e24c405b85f70716520c50085290cc22ebc36b81170d9a077422f80a90e6e215c1de800d00de24549418c12802300445568173003615741d183a50ce6322c1318c0880a3002c16b404580160cea021c0030716323448a85310ce5007e1c58389151d00460218003044207ec27f833f0d161b8c1cf801117aa023c023801f029e0a1400780ab0422072436f830511923d0c79887810eee3d1c62a8f4b181a07d44ae40438016000c00f85750d662e4403a812d0571010604683b71ba5007e00580030022053c0fd8bd506e606346658ccd0e22007a01fc05f121500b60158ec0800f000c003831d00dd00ae0b08ec88027000c3e58c22802327ac00980108043077c19f84ff073e0dec015401180360dec0088117029e336460e8801073e13fc19f81df23660084015ca3904da0b2c50787dd1c0a4b5c5614021981226546b4843b00d2007e83c8c688027029c64540118006002c323801b067e13fc345839f06f6004402786b301d614740ef804719b215d42ea845500de004c0348407038e046c00a80411b05004e00984fe8037002c0bd4011829e05d427f801100271d4c0008b908023002c323814f025a0634034400b8ebe000e0018b2f0006335c045800b023617d400180b72196204440787e50fc600442589309022e003c27f87372312339a008c00b0dc60cfa007c285009d002e0ba8003165e002c001808b001e05cc64980b3072653d463f88110fca02dc001808b002e12cc37187370962264c1428ce6801f000c66b400b8006335c0018b2f0022117c0b9800f011617cc081851d001612d47bb88110fca12bc3718173000602cc00b8c7e802305cc007808b0be6040c28e800b096a000c08b8b2f03660e4c2b588170752012a007c003131a02dc2e483a50ab9002e64980038006037400785090dce006c049800b055a04ac030400b801e0a5c00d80030cd619a400f83190026002c69780108017003c284808b0a4e000c06e800b052e006c335816f00a1004600785090116149c00180dd052e006c335833d008a027c91680110041004e00180dd001e006c14b866b09860cf404585272922004c010c49f0135006e007850909860e9419e800302560114005808b0a4e019c08181490a3a032400d802100564bdc01684b7007e027c63d9490807f022c293800f0a12002c03381030a3a130c19e812b00564bdc02280c900360e9401684b7088e0a5c38f86610cce01542b1800300422c7408b873701ba242452e804300ba176408f8ca500b500b60a481030116149c038840902b6020a015c00b00ce040c28e800301ba003c14b803f005619b422083010116015402285630a12008458e801b02560a4406484c30e6e397c339839527fe09e4302402b8016040c28e800f0522052428483a5008a007c045852700561b7c11c802d041a4e742824021852205241d2829701ba04ac005807907be014c290866d09be04140ad892f0dbd003e00180dd0116149c007803f004223e4095800301ba003c01f8061803e0cb2010c12b003e008413a80c7019226547ae400f8036007c13a812b004202f400180dd0016031c072800f086a229c8fd88fd016a389a007c00b003e0394095802100aa000c06e808b0a4e0f5c3c685e70b620214077858723f60c1c09a83cd00c2003c491828b1a3640c202dc05b206e04dc7e3405b80b604dc37286752071016e03984751f99015602a805b0116149c15d840f0181016e00f812b0042022c005805b052e031c13a902f01323e5202dc01f02560084045852700aa002c31391fd00b601f413a8e8e80fb015431480450116149c31391fd0022119c00983570006007c00580e5085234bc005801f01ca1424095808b0a4e05e40ba809f292201e404494d70a41015603380550a12000c06e812b008a007c005808b0a4e040c148851d0036045c0648e5b088201f4825812326c23c0c015847520cd01f600d800b02560154148804501923d8c001807d022e040c28e81490a120e9406e8441209602b40ac8f03019a11d48179067047251dc03f939d007d02b600581030a3a000c220801b025601540648f6300fa130c04580ad06021e340a084570fee2c748d98cdb023d02b600180dd0016419402a85090dce024c81e901703a202b2064c199011502b68329053209640f47e58a15202d01fe08a84c480fb142414b812b003e01e404483df29ae0c6202ac01b018e04ac00589950116149c0c98f62808b14dc001c003132a031c095800b0116149c00d807f06620dac7b140038116) (ReplayFast.packedGroup 6 0x13a40064009801a002427480030022006c58e85770027004c2e7845500dd004e008800d02e629da004c01b001a00241db8011163a003c00280171c79003e008800d02e6060a004c0030022002c00d8b1d0aee00340028379064a09fc0048dfb09fd0026006800524ce17fc334832504fe0de40b9801708221c4c1038009001e14040098015874e058474e4013958a01ec052400f802e0034024804102c20e9a004c00b0736427401f934c800b002c0088003000a004c1ac810d002e003400482d1004a0cfc0bb856d001e1acc9a98af5002a04742888e5a801f000c008800d0012009427f80770dee05dc2b68031014e0014009810d043a0a14007851d00a600bc199843f004205c40324025800a004c004810d004a0a1400783330006003401483b7005615b40bb402b8022005c0068e1729d60b640b840298006005c006802b008e28e474e80c70ada0ff47144025800a004c00482d1021a087409680030016011c2ba8017001a147472d8e9d096a4e6c07c802c801341e40044023808e1362004c00b00060014009810d09b6027416d821d06b2005c00692050b2602eca4780a7073e0cfc1fc800900520ccc9d092d91be2011c8f584d900560ecc041401382e60032002c00d02e6000c0058011001a0de40118013004a0c9415880050ada00cc142800f076e0ebc0948a0f038e0cfc017819303be092417381711e0500ce0118025055a00341928caf09fe44f40de8011002e00341db88fd158d00960118013001a00946578fb7006600d401d40338046004c01981b3001a0de40128caf1f6e005c01c804322820f0427482f9047608f469b404380160de427f80771b3e00c437c8de2807332bc7db8035001900ce0068023002600946578fb7006a008c009802512be00340538032804b000c142928300d215b4012403594be0be401740338022005c0b882150dbe386a015c0110006005c02781710055004e01c80128047002c0018011002e008c01982b10e3a2b1a019c00b0046004c16d800d006a00cc3598003002e011c062403780222b1a01ac00b001a138c011801305b632bc00b8301055a1acc01b80351da500de00185750aaa2a1c5d381a3172900d6005800300221acc16d8017001a1dd43b08ed5037a2c7438080a11591004e00580030aea005c0238e9d0562004a011c25b001200d4941809d01fe041c01b8593080210a40a584fb012e1c543948022806f003401a84db043a00241bc8037053a0edc1d78a0f010500de001800d006a0274004825b006e10fc28c804514be010c063877c808b0044001825b00c605c47a44043801a297c4ca4037802e13ec83c9205283e030ca0481a6806b0044001800912be096c00b800d163a15dc01b9419006900de0088003001a2c742bb800912be096c00b810b24b600d6a7583b7004b000c00b80471d39005e006803700ea31ec00b8285004a502c0228043006a05cc084404380ea005c01b8042808b0114021914100b23222022c285043a13fc28e807708821bdc02940438c7a032a00bc01100062c742bb800d006e138c0b98016806f000c0058011006e01d412d8025163a15dc021800d02e6012c8fa85c50c520e7c19f800904ae4724010821502e23d0a01bc00b0006004402186f100ea003401b8285008a012c03486fb078e12ac2b68173067e003c3758021042a05c40558f428097029c0064045801a010c018839b06f20c94025940b228100de006804300620e6c01b8379008a4504192804b867e1f7c1dc4045801a010c01b803100ae518424f85fe806f002ca5e8036808713fc006403780161b84907837f0129007e0088036802f00440018a7716620ddc00f400d80222bfc005800300220c8400b822114ee1724941948314020e2c2ae85310a5201bc36386ff071a28449bd8add06ca010c1d5827b01de213c42886db108620b404389d10b6600340408acc802f002c00880170b9100de25e8b16802f004457f80110006005c0ba87ff006e0e142948b1d26f615dc022800d022e036c4ca80c70096096c0d284cd1f51012e0019483008e3e547d18273041a01b436d4045870a14a42988527033204a406d8995018e3d840b08f62806f00dc0ba404380220e2c110855d0a6214a4508838d26f6054a01bc00b002e2804a4194bd241e4ca443a80b10bc1005e00b801115fd006e0238002802f00441108a770022000c190864707161574a4185310a520e343638acd15ba2bd4498814510a6021c3fd86db01de006c4df80168057011c709401f808e4d0a00dc0030aea050a009cecd0d661dd476440118006011c00d80130022024408b804f0ab6003c00480b70096337403493430c8e0dcc5ee401b8016004c00884bd0122045c075801b2832244c00f86b300063b043b487751d8e3b14123869f106e06b200fc0030016004400d89132832031c00985750122045c0a7817502c2017c359800300561da43ba8ecf1d9a30e40d3847d017220da00dc0030aea004425e80b700ea0c7c715401780120032009c01302e62a1c00b801103ba17dc78d8a95002e045c0098011016e17dc053833f157200843718a8f26124b4c6b940178006004c0238011016e029c27f8a8700021d4c5b080688027004c54f801b1422000c023801b0e3600446fb880f0ff60fec40887e50fe202dc2fb801f0716520c50080170a52))) (q (ReplayFast.packedGroup 4 0x96c0bb8af5023a396200cc009000e04a412d801f003500260088003000e005c00481290032027458e80470aee3a7200cc009000200340038017076e232c6a140098002001400b800d0e120b22000c01100022c7410e851d002200040968b1c800300440068173000238149618025076e004c0104001801203ac28e800104b60044003800d09fe00c40bb8129002e2bd4007c11d000639743ba8e60800303ac28e800f007a003427f8753000200da007c00b001200340038005002e027427f803100ee009c37b80ae801300240058005009a1aca004c0eb0a3a00440068b1d001200140b98025076a0edc1328021001e03d415b8283003229b2012c011001a00140b980170c9e004e07a8a76801300340b982e2800f000c0088009001a004c06584b5003605cc0d9832520f205dc2b6800714ed004e001802502c2004a012c0cb0011006e00580030022005c2ba86b30b3e00b200ac003008e5332009c017008e41e40bb856d1d3900260088003001a0e6c0028173002e2c742bb80090026006c19285ff166e00940238014804b0814a7840218006001400b80471c79006e0088b1d000a005c00d800f1c7a004c1db800c8027000c0088b1d0aee00341cd8021004a0c040094025801600440018b1d001e001400693e300361b841438ff68043) (q (ReplayFast.packedGroup 3 0x14003806b09ee199c26d800102de003400b833f1456028c6e380230005001e004800102c20034003800509fe03cc03b400980222c740018011001a15dc0008161000a05cc00b80131c89000600280170012006400790e5003e000c008800b0196001400b8019001e011c0068001002a0ed40038177014e13fc57a803100ee047482186f91bf60762007c00b00220064004800d000e005c00d809d050a05dc27f86b315ea00c4007401b8022002400683b7163a006c00e801f84b6007a00ec0030022005c0008019001a001c002817302ee029c27f8af5006204742d0801d0e020c0a00dc011002e002400c80070036) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38165 : (runProg 6 (evenMask 217) (s38165,get4 s38165 0) p38165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h12 h56 h64 h72 h76 h79 h80 h84 h103 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7267,(R u1 Z3 1)⟩,⟨Z1131,(R Z4560 u103 103),Z1131,Z1131⟩,⟨Z1800,(R (R Z5555 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u64 Z2441 64),Z6654,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z7498,(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z5079 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,(R (R Z5703 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u49 Z2591 49),(R Z6813 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,Z4143,Z7615,Z502⟩,⟨Z1413,(R (R Z5269 u79 79) u103 103),Z1413,Z1413⟩,⟨Z2162,(R Z5958 u4 4),Z2162,Z2162⟩,⟨Z2958,Z6924,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4356 u56 56) u120 120),Z7770,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5383 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2269,Z6262,Z2269,Z2269⟩,⟨(R u64 Z3069 64),Z7093,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7321,(R u65 Z32 65)⟩,⟨Z1149,(R Z4623 u103 103),Z1149,Z1149⟩,⟨Z1830,(R (R Z5581 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2502 49),(R Z6732 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z292,Z3729,Z7516,Z292⟩,⟨Z1341,Z5145,Z1341,Z1341⟩,⟨Z1983,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1983,Z1983⟩,⟨Z2652,(R Z6834 u4 4),Z2652,Z2652⟩⟩,⟨⟨Z554,(R (R Z4190 u79 79) u84 84),Z7654,Z554⟩,⟨(R u12 Z1432 12),(R Z5296 u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨Z2988,Z6973,Z2988,Z2988⟩⟩,⟨⟨(R Z933 u84 84),Z4430,Z7835,(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5409 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u128 128),Z7120,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7348,(R u65 Z69 65)⟩,⟨Z1182,Z4663,Z1182,Z1182⟩,⟨Z1857,Z5636,Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R Z6755 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3794,Z7543,(R (R Z347 u72 72) u79 79)⟩,⟨Z1359,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1359,Z1359⟩,⟨Z2041,(R (R Z5803 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z6857 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4235 u79 79),Z7694,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨(R u127 Z3026 127),Z7016,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z990,Z4487,Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5460 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,Z6462,Z2329,Z2329⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7174,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7374,(R u65 Z127 65)⟩,⟨(R u8 Z1207 8),(R (R Z4712 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z1905 109),(R (R Z5676 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),(R Z6776 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7573,(R u65 Z434 65)⟩,⟨Z1393,(R Z5233 u79 79),Z1393,Z1393⟩,⟨(R u109 Z2121 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2786 u120 120),Z6889,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4300 u56 56) u84 84) u120 120),Z7721,(R u80 Z712 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5358 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2245,Z6182,Z2245,Z2245⟩,⟨(R u64 Z3053 64),Z7060,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4527,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5500,Z1753,Z1753⟩,⟨(R u109 Z2361 109),Z6542,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z7210,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7290,(R u65 Z20 65)⟩,⟨Z1135,(R (R Z4575 u56 56) u120 120),Z1135,Z1135⟩,⟨(R Z1813 u103 103),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2468 80),(R Z6714 u4 4),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u8 Z251 8),Z3690,Z7503,(R u8 Z251 8)⟩,⟨Z1304,Z5091,Z1304,Z1304⟩,⟨Z1962,Z5722,Z1962,Z1962⟩,⟨(R u113 Z2605 113),(R Z6819 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4155,Z7634,(R Z506 u76 76)⟩,⟨Z1417,(R Z5280 u79 79),Z1417,Z1417⟩,⟨Z2171,(R Z5978 u4 4),Z2171,Z2171⟩,⟨Z2967,Z6947,Z2967,Z2967⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4379,Z7789,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5387 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2274,Z6278,Z2274,Z2274⟩,⟨Z3080,Z7102,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z7333,(R u1 Z41 1)⟩,⟨Z1158,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1158,Z1158⟩,⟨Z1845,(R Z5590 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2507 113),(R Z6737 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3738,Z7523,(R Z296 u72 72)⟩,⟨Z1345,(R (R Z5161 u56 56) u120 120),Z1345,Z1345⟩,⟨Z1996,Z5774,Z1996,Z1996⟩,⟨Z2668,(R Z6839 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4206 u79 79),Z7662,(R (R Z561 u76 76) u79 79)⟩,⟨Z1446,(R (R (R Z5303 u56 56) u79 79) u120 120),Z1446,Z1446⟩,⟨Z2191,Z6050,Z2191,Z2191⟩,⟨Z2992,Z6983,Z2992,Z2992⟩⟩,⟨⟨Z957,Z4447,Z957,Z957⟩,⟨(R u64 Z1624 64),(R Z5415 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2312 45),Z6406,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7129,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7354,(R u1 Z99 1)⟩,⟨Z1190,Z4675,Z1190,Z1190⟩,⟨Z1861,(R (R Z5647 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z6759 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3821,Z7549,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1369,(R (R Z5206 u79 79) u84 84),Z1369,Z1369⟩,⟨(R Z2051 u56 56),(R (R Z5812 u56 56) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2754,(R Z6863 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4243 u79 79),Z7702,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1479 29),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2230,Z6123,Z2230,Z2230⟩,⟨(R u127 Z3031 127),Z7024,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z996,Z4494,Z996,Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5469 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2333 45),Z6478,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3276 64),Z7180,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z7380,Z139⟩,⟨(R u8 Z1215 8),Z4722,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1924,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2557 113),(R Z6798 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,Z7580,(R u65 Z447 65)⟩,⟨Z1400,(R Z5245 u79 79),Z1400,Z1400⟩,⟨Z2138,(R (R Z5848 u56 56) u120 120),Z2138,Z2138⟩,⟨(R u127 Z2831 127),Z6894,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4314,Z7733,(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u12 Z2249 12),Z6198,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 Z3057 64),Z7065,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1095,Z4535,Z1095,Z1095⟩,⟨Z1760,Z5523,Z1760,Z1760⟩,⟨(R u109 Z2365 109),Z6558,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,Z7224,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7310,(R u65 Z24 65)⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨(R u80 Z2479 80),(R Z6719 u4 4),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u8 Z262 8),Z3710,Z7507,(R u8 Z262 8)⟩,⟨Z1323,(R Z5107 u103 103),Z1323,Z1323⟩,⟨Z1968,(R (R Z5743 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2615 113),(R Z6823 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z4162,Z7640,Z510⟩,⟨Z1422,(R (R Z5285 u79 79) u103 103),Z1422,Z1422⟩,⟨Z2177,(R Z5994 u4 4),Z2177,Z2177⟩,⟨Z2978,Z6951,Z2978,Z2978⟩⟩,⟨⟨Z906,Z4399,Z7801,Z906⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2282,Z6354,Z2282,Z2282⟩,⟨Z3087,Z7109,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7337,(R u1 Z45 1)⟩,⟨Z1172,(R Z4642 u103 103),Z1172,Z1172⟩,⟨Z1849,Z5605,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z6743 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3759,Z7531,Z300⟩,⟨Z1349,Z5176,Z1349,Z1349⟩,⟨Z2002,Z5780,Z2002,Z2002⟩,⟨(R Z2678 u84 84),(R Z6843 u4 4),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4214 u79 79),Z7670,(R u12 Z568 12)⟩,⟨(R Z1462 u76 76),(R (R (R Z5308 u56 56) u79 79) u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨Z2996,Z6987,Z2996,Z2996⟩⟩,⟨⟨Z962,Z4459,Z962,Z962⟩,⟨(R u80 Z1640 80),Z5428,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,Z7146,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z7362,(R u1 Z103 1)⟩,⟨Z1196,Z4683,Z1196,Z1196⟩,⟨Z1865,(R Z5655 u103 103),Z1865,Z1865⟩,⟨(R u49 Z2529 49),(R Z6767 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3847,Z7558,(R u8 Z363 8)⟩,⟨Z1383,(R Z5223 u79 79),Z1383,Z1383⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z5828 u56 56) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2777,(R Z6869 u4 4),Z2777,Z2777⟩⟩,⟨⟨(R Z692 u16 16),(R Z4262 u84 84),Z7707,(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5347 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨Z3035,Z7039,Z3035,Z3035⟩⟩,⟨⟨Z1004,Z4502,Z1004,Z1004⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨(R u45 Z2337 45),Z6502,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),Z7202,(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3653,Z7489,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5060 u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1937,(R (R Z5689 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2576 49),(R Z6803 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4122 u79 79),Z7588,(R u12 Z463 12)⟩,⟨Z1404,(R Z5252 u79 79),Z1404,Z1404⟩,⟨Z2152,Z5855,Z2152,Z2152⟩,⟨(R u113 Z2921 113),Z6906,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,Z4334,Z7741,Z750⟩,⟨(R u29 Z1507 29),(R Z5370 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2254,Z6214,Z2254,Z2254⟩,⟨Z3061,Z7085,Z3061,Z3061⟩⟩,⟨⟨Z1114,Z4542,Z1114,Z1114⟩,⟨Z1765,(R (R Z5528 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u45 Z2386 45),Z6582,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,Z7232,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7314,(R u65 Z28 65)⟩,⟨Z1145,(R (R Z4607 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1823,(R (R Z5573 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u49 Z2492 49),(R Z6725 u4 4),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z282,Z3718,Z7512,Z282⟩,⟨Z1331,(R (R Z5123 u56 56) u120 120),Z1331,Z1331⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨Z2648,(R Z6830 u4 4),Z2648,Z2648⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4175 u56 56) u120 120),Z7646,(R u12 Z518 12)⟩,⟨Z1426,(R (R Z5289 u79 79) u103 103),Z1426,Z1426⟩,⟨Z2182,(R Z6010 u4 4),Z2182,Z2182⟩,⟨Z2984,Z6956,Z2984,Z2984⟩⟩,⟨⟨Z927,(R (R Z4408 u56 56) u120 120),Z7821,Z927⟩,⟨(R u29 Z1567 29),(R Z5401 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2293 u76 76),Z6369,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3094,Z7114,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,Z7344,(R u65 Z65 65)⟩,⟨Z1178,(R (R Z4658 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1853,(R Z5626 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z6751 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3763,Z7536,(R u8 Z310 8)⟩,⟨Z1355,(R (R Z5188 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u8 Z2034 8),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2708 113),(R Z6850 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R Z4223 u79 79) u103 103),Z7688,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5318 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,Z6082,Z2215,Z2215⟩,⟨Z3009,Z7001,Z3009,Z3009⟩⟩,⟨⟨(R Z984 u84 84),Z4475,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1654 u128 128),Z5449,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7155,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7367,(R u65 Z117 65)⟩,⟨Z1200,Z4698,Z1200,Z1200⟩,⟨Z1869,Z5660,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z6771 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3855,Z7569,(R (R u8 Z377 8) u16 16)⟩,⟨Z1389,(R Z5229 u79 79),Z1389,Z1389⟩,⟨(R u45 Z2089 45),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2781 u120 120),(R Z6875 u4 4),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4278 u84 84),Z7715,(R u80 Z708 80)⟩,⟨(R u93 Z1491 93),(R Z5352 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨(R u127 Z3043 127),Z7054,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u29 Z1044 29),Z4519,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,(R Z5486 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2357 109),Z6522,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7206,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3674,Z7493,(R u65 Z221 65)⟩,⟨Z1254,(R Z5071 u79 79),Z1254,Z1254⟩,⟨Z1946,(R (R Z5698 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u49 Z2587 49),(R Z6809 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z4132,Z7602,Z478⟩,⟨Z1409,(R Z5256 u79 79),Z1409,Z1409⟩,⟨Z2158,(R (R Z5863 u56 56) u120 120),Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z6912,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4342,Z7749,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2260 12),Z6246,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3065 64),Z7089,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1124,Z4555,Z1124,Z1124⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨(R u109 Z2409 109),Z6614,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3433,Z7246,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,Z7275,(R u1 Z11 1)⟩,⟨Z1132,Z4562,Z1132,Z1132⟩,⟨Z1801,(R Z5559 u103 103),Z1801,Z1801⟩,⟨(R u64 Z2449 64),Z6678,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7499,(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,(R (R Z5713 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2602 113),(R Z6815 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z4147,Z7620,Z503⟩,⟨Z1414,(R Z5271 u79 79),Z1414,Z1414⟩,⟨Z2164,(R Z5962 u4 4),Z2164,Z2164⟩,⟨Z2959,Z6925,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4359,Z7773,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5384 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2270,Z6266,Z2270,Z2270⟩,⟨(R u64 Z3070 64),Z7095,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7325,(R u65 Z34 65)⟩,⟨Z1151,(R Z4626 u103 103),Z1151,Z1151⟩,⟨Z1832,(R (R Z5582 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2503 49),(R Z6734 u4 4),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z293,Z3733,Z7517,Z293⟩,⟨Z1342,Z5148,Z1342,Z1342⟩,⟨Z1984,(R Z5766 u103 103),Z1984,Z1984⟩,⟨(R Z2653 u56 56),(R Z6835 u4 4),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z558,(R Z4194 u79 79),Z7658,Z558⟩,⟨(R u12 Z1433 12),(R Z5298 u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨Z2989,Z6975,Z2989,Z2989⟩⟩,⟨⟨Z934,(R Z4440 u103 103),Z7840,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5410 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2304 45),Z6382,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3102,Z7121,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7350,(R u65 Z70 65)⟩,⟨Z1183,Z4664,Z1183,Z1183⟩,⟨Z1858,(R (R Z5639 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z6756 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3795,Z7544,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1360,(R (R Z5202 u79 79) u84 84),Z1360,Z1360⟩,⟨(R u8 Z2043 8),(R (R Z5807 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2726 113),(R Z6858 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R (R Z4238 u56 56) u79 79) u120 120),Z7698,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5329 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z3028,Z7017,Z3028,Z3028⟩⟩,⟨⟨Z991,Z4490,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5461,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),Z6466,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7176,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7375,(R u65 Z128 65)⟩,⟨(R u8 Z1209 8),(R (R Z4714 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1906 109),(R Z5680 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),(R Z6793 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7575,(R u65 Z440 65)⟩,⟨Z1394,(R Z5240 u79 79),Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z5844,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6890,Z2787,Z2787⟩⟩,⟨⟨Z714,(R Z4302 u84 84),Z7724,Z714⟩,⟨Z1500,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1500,Z1500⟩,⟨(R u12 Z2246 12),Z6186,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3054,Z7061,Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1083 93),Z4530,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,(R (R Z5503 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u109 Z2362 109),Z6546,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z7212,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7307,(R u65 Z21 65)⟩,⟨Z1136,(R (R Z4576 u56 56) u120 120),Z1136,Z1136⟩,⟨(R Z1814 u103 103),(R Z5563 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2470 80),(R Z6715 u4 4),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z255,Z3691,Z7504,Z255⟩,⟨Z1307,Z5092,Z1307,Z1307⟩,⟨Z1963,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2612 113),(R Z6820 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4156,Z7635,(R Z507 u76 76)⟩,⟨Z1418,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1418,Z1418⟩,⟨Z2172,(R Z5982 u4 4),Z2172,Z2172⟩,⟨Z2970,Z6948,Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4388,Z7797,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5390 u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2276,Z6282,Z2276,Z2276⟩,⟨Z3081,Z7104,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z7334,(R u1 Z42 1)⟩,⟨Z1160,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1160,Z1160⟩,⟨Z1846,(R (R Z5594 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2508 113),(R Z6740 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3741,Z7524,(R Z297 u72 72)⟩,⟨Z1346,Z5163,Z1346,Z1346⟩,⟨Z1998,(R (R Z5775 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2675 u120 120),(R Z6840 u4 4),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4207 u79 79),Z7664,(R Z562 u76 76)⟩,⟨Z1452,(R Z5304 u79 79),Z1452,Z1452⟩,⟨Z2197,Z6054,Z2197,Z2197⟩,⟨Z2993,Z6984,Z2993,Z2993⟩⟩,⟨⟨Z958,(R (R Z4454 u56 56) u120 120),Z958,Z958⟩,⟨(R Z1627 u16 16),Z5420,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2313 109),Z6410,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7137,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7355,(R u1 Z100 1)⟩,⟨Z1191,(R (R Z4678 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1862,(R (R Z5648 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z6761 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3823,Z7550,(R (R Z352 u79 79) u103 103)⟩,⟨Z1370,(R Z5213 u79 79),Z1370,Z1370⟩,⟨Z2067,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2067,Z2067⟩,⟨Z2768,(R Z6864 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4246 u79 79),Z7703,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5340 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2232,Z6126,Z2232,Z2232⟩,⟨(R u127 Z3032 127),Z7028,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z998,Z4496,Z998,Z998⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u45 Z2334 45),Z6482,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3277 64),Z7181,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3647,Z7383,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1218 8),Z4723,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1925,(R Z5684 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2558 113),(R Z6799 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7581,(R u65 Z452 65)⟩,⟨Z1401,(R Z5247 u79 79),Z1401,Z1401⟩,⟨Z2145,Z5850,Z2145,Z2145⟩,⟨(R (R Z2836 u103 103) u120 120),Z6901,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4316,Z7734,(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5366 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2251 12),Z6202,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u64 Z3058 64),Z7082,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1107,(R (R Z4538 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1761,(R Z5524 u103 103),Z1761,Z1761⟩,⟨Z2382,Z6570,Z2382,Z2382⟩,⟨Z3341,Z7227,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7311,(R u65 Z25 65)⟩,⟨Z1142,Z4595,Z1142,Z1142⟩,⟨Z1819,(R (R Z5568 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2482 u128 128),(R Z6720 u4 4),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u8 Z263 8),Z3712,Z7508,(R u8 Z263 8)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨Z1969,(R (R Z5747 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2616 113),(R Z6824 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4163,Z7641,(R Z511 u76 76)⟩,⟨(R u12 Z1423 12),(R (R Z5286 u79 79) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2178,(R Z5998 u4 4),Z2178,Z2178⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨Z907,Z4404,Z7809,Z907⟩,⟨(R u29 Z1556 29),(R Z5398 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2285,Z6358,Z2285,Z2285⟩,⟨Z3088,Z7110,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7340,(R u65 Z62 65)⟩,⟨Z1173,(R Z4643 u103 103),Z1173,Z1173⟩,⟨Z1850,(R (R Z5613 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R Z6745 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3760,Z7532,(R u8 Z303 8)⟩,⟨Z1350,(R (R Z5179 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2003,(R (R Z5783 u56 56) u120 120),Z2003,Z2003⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6845 u4 4),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4215 u79 79),Z7671,(R u12 Z569 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5310 u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨Z2997,Z6989,Z2997,Z2997⟩⟩,⟨⟨Z979,Z4462,Z979,Z979⟩,⟨(R u80 Z1644 80),Z5434,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7147,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7363,(R u1 Z104 1)⟩,⟨Z1197,Z4686,Z1197,Z1197⟩,⟨Z1866,Z5656,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z6768 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3850,Z7559,(R u8 Z369 8)⟩,⟨Z1384,(R Z5224 u79 79),Z1384,Z1384⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5829 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2778,(R Z6871 u4 4),Z2778,Z2778⟩⟩,⟨⟨(R Z693 u16 16),(R Z4270 u84 84),Z7709,(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2238,Z6142,Z2238,Z2238⟩,⟨(R u127 Z3037 127),Z7041,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z1007,Z4503,Z1007,Z1007⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u45 Z2338 45),Z6506,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u63 63) 64),Z7203,(R u64 (R (R Z3289 u56 56) u63 63) 64),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3656,Z7490,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5061 u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1940,Z5693,Z1940,Z1940⟩,⟨(R u49 Z2577 49),(R Z6804 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4123 u79 79),Z7591,(R u12 Z471 12)⟩,⟨Z1406,(R Z5253 u79 79),Z1406,Z1406⟩,⟨Z2154,(R (R Z5857 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u113 Z2927 113),Z6907,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4336,Z7742,(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R Z5371 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2255 12),Z6222,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3062,Z7086,Z3062,Z3062⟩⟩,⟨⟨Z1119,Z4544,Z1119,Z1119⟩,⟨Z1770,Z5529,Z1770,Z1770⟩,⟨(R u45 Z2393 45),Z6586,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3397,Z7233,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,Z7315,(R u65 Z29 65)⟩,⟨Z1146,(R (R Z4608 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1824,(R (R Z5577 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2493 49),(R Z6726 u4 4),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z283,Z3719,Z7513,Z283⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨Z1974,(R (R Z5757 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2649 u56 56),(R Z6831 u4 4),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4176 u56 56) u120 120),Z7647,(R u12 Z519 12)⟩,⟨(R u12 Z1427 12),(R (R Z5290 u79 79) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2183,(R Z6014 u4 4),Z2183,Z2183⟩,⟨Z2985,Z6957,Z2985,Z2985⟩⟩,⟨⟨(R Z930 u84 84),Z4416,Z7824,(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5403 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2294 u76 76),Z6370,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3098,Z7116,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,Z7345,(R u65 Z66 65)⟩,⟨Z1179,(R (R Z4659 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1854,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R Z6752 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3764,Z7537,Z314⟩,⟨Z1356,(R (R Z5194 u79 79) u84 84),Z1356,Z1356⟩,⟨Z2035,(R Z5793 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2713 113),(R Z6851 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4226 u79 79),Z7689,(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5320 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6090,Z2217,Z2217⟩,⟨(R Z3020 u63 63),Z7003,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R Z985 u84 84),Z4479,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z6450,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3209 u125 125),Z7160,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7370,(R u65 Z118 65)⟩,⟨Z1201,Z4702,Z1201,Z1201⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R Z6772 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3856,Z7570,(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1390,(R Z5230 u79 79),Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z5838,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2782 u120 120),(R Z6876 u4 4),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4282 u84 84) u103 103),Z7716,(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R Z5354 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨(R u127 Z3044 127),Z7055,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4522 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,(R (R Z5490 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u109 Z2358 109),Z6526,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7207,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3675,Z7494,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z5073 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5699,Z1948,Z1948⟩,⟨(R u49 Z2588 49),(R Z6810 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z4134,Z7605,Z491⟩,⟨Z1410,(R Z5259 u79 79),Z1410,Z1410⟩,⟨Z2159,(R (R Z5864 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z6918,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4347,Z7751,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1528 93),(R Z5379 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u12 Z2261 12),Z6250,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3066,Z7090,Z3066,Z3066⟩⟩,⟨⟨Z1125,Z4556,Z1125,Z1125⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6630,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3434,Z7249,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7278,(R u1 Z18 1)⟩,⟨Z1133,Z4563,Z1133,Z1133⟩,⟨Z1811,(R Z5560 u103 103),Z1811,Z1811⟩,⟨(R u64 Z2452 64),Z6682,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z244,Z3688,Z7501,Z244⟩,⟨(R u93 Z1292 93),(R Z5081 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,(R Z5717 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2603 113),(R Z6816 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z4150,Z7625,Z504⟩,⟨Z1415,(R (R (R Z5273 u56 56) u79 79) u120 120),Z1415,Z1415⟩,⟨Z2165,(R Z5966 u4 4),Z2165,Z2165⟩,⟨Z2962,Z6926,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,Z7774,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5385 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2271,Z6270,Z2271,Z2271⟩,⟨(R u64 Z3071 64),Z7096,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7326,Z35⟩,⟨Z1154,(R Z4627 u103 103),Z1154,Z1154⟩,⟨Z1835,Z5584,Z1835,Z1835⟩,⟨(R u49 Z2505 49),(R Z6735 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3735,Z7519,(R Z294 u72 72)⟩,⟨Z1343,(R Z5149 u103 103),Z1343,Z1343⟩,⟨Z1987,Z5769,Z1987,Z1987⟩,⟨(R Z2654 u56 56),(R Z6836 u4 4),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4196 u79 79),Z7660,(R (R Z559 u76 76) u79 79)⟩,⟨Z1440,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1440,Z1440⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨Z2990,Z6976,Z2990,Z2990⟩⟩,⟨⟨Z936,Z4442,Z7844,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5412 u56 56) u84 84) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3103 u128 128),Z7122,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7351,(R u65 Z71 65)⟩,⟨Z1184,Z4666,Z1184,Z1184⟩,⟨Z1859,(R (R Z5643 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2522,(R Z6757 u4 4),Z2522,Z2522⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3799,Z7546,(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,(R (R Z5203 u79 79) u84 84),Z1362,Z1362⟩,⟨(R u8 Z2045 8),Z5808,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2731 u125 125),(R Z6860 u4 4),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4239 u56 56) u79 79) u120 120),Z7699,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2225,Z6121,Z2225,Z2225⟩,⟨Z3029,Z7019,Z3029,Z3029⟩⟩,⟨⟨Z993,Z4491,Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),Z6470,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7177,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7377,(R u65 Z129 65)⟩,⟨Z1212,(R (R Z4715 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u109 Z1917 109),(R Z5681 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2555 113),(R Z6794 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7576,(R u65 Z441 65)⟩,⟨Z1395,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1395,Z1395⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R Z2810 u56 56),Z6892,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z715,(R Z4306 u84 84),Z7725,Z715⟩,⟨(R u29 Z1501 29),(R Z5360 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,Z6190,Z2247,Z2247⟩,⟨Z3055,Z7062,Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,(R (R Z5504 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u109 Z2363 109),Z6550,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z7215,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7308,(R u65 Z22 65)⟩,⟨Z1137,Z4583,Z1137,Z1137⟩,⟨Z1815,(R Z5564 u103 103),Z1815,Z1815⟩,⟨(R u80 Z2474 80),(R Z6717 u4 4),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u8 Z258 8),Z3707,Z7505,(R u8 Z258 8)⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨Z1966,(R (R Z5734 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2613 113),(R Z6821 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4158 u103 103),Z7636,(R Z508 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5282 u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2174,(R Z5986 u4 4),Z2174,Z2174⟩,⟨Z2973,Z6949,Z2973,Z2973⟩⟩,⟨⟨Z894,(R Z4391 u103 103),Z7798,Z894⟩,⟨Z1553,(R (R Z5391 u84 84) u103 103),Z1553,Z1553⟩,⟨Z2279,Z6286,Z2279,Z2279⟩,⟨Z3082,Z7107,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7335,(R u1 Z43 1)⟩,⟨Z1167,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1167,Z1167⟩,⟨Z1847,Z5595,Z1847,Z1847⟩,⟨(R u113 Z2509 113),(R Z6741 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z298,Z3756,Z7525,Z298⟩,⟨Z1347,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1347,Z1347⟩,⟨Z1999,Z5776,Z1999,Z1999⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6841 u4 4),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4210 u79 79),Z7667,(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5305 u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨Z2994,Z6985,Z2994,Z2994⟩⟩,⟨⟨Z959,(R (R Z4455 u56 56) u120 120),Z959,Z959⟩,⟨Z1637,Z5426,Z1637,Z1637⟩,⟨(R u109 Z2314 109),Z6414,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),Z7138,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z7356,(R u1 Z101 1)⟩,⟨Z1193,(R (R Z4679 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1863,Z5653,Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z6765 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3830,Z7552,(R u8 Z356 8)⟩,⟨Z1380,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1380,Z1380⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2769,(R Z6866 u4 4),Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4247 u79 79),Z7705,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5341 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨Z3033,Z7029,Z3033,Z3033⟩⟩,⟨⟨Z1000,(R (R Z4498 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u45 Z2335 45),Z6486,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3280 64),Z7183,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3649,Z7385,(R (R Z189 u72 72) u76 76)⟩,⟨Z1229,(R (R Z5057 u79 79) u84 84),Z1229,Z1229⟩,⟨Z1928,(R Z5685 u103 103),Z1928,Z1928⟩,⟨Z2574,(R Z6800 u4 4),Z2574,Z2574⟩⟩,⟨⟨Z455,Z3889,Z7582,Z455⟩,⟨Z1402,(R Z5248 u79 79),Z1402,Z1402⟩,⟨Z2150,(R (R Z5853 u56 56) u120 120),Z2150,Z2150⟩,⟨Z2893,Z6903,Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),Z4318,Z7735,(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5368 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2252 12),Z6206,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u64 Z3059 64),Z7083,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1108,(R (R Z4539 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨(R u45 Z2383 45),Z6574,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3392,Z7229,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7312,(R u65 Z26 65)⟩,⟨Z1143,Z4604,Z1143,Z1143⟩,⟨Z1820,Z5569,Z1820,Z1820⟩,⟨(R u49 Z2490 49),(R Z6723 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3715,Z7509,Z267⟩,⟨Z1329,(R (R Z5111 u56 56) u120 120),Z1329,Z1329⟩,⟨Z1971,(R (R Z5748 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R Z6826 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z4166,Z7643,Z512⟩,⟨Z1424,(R (R Z5287 u79 79) u103 103),Z1424,Z1424⟩,⟨Z2179,(R Z6002 u4 4),Z2179,Z2179⟩,⟨Z2982,Z6953,Z2982,Z2982⟩⟩,⟨⟨Z908,(R (R Z4406 u56 56) u120 120),Z7810,Z908⟩,⟨(R u29 Z1564 29),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u76 76),Z6362,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3092,Z7111,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,Z7341,(R u65 Z63 65)⟩,⟨Z1175,Z4650,Z1175,Z1175⟩,⟨Z1851,(R (R Z5621 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2513 113),(R Z6748 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3761,Z7533,(R u8 Z308 8)⟩,⟨Z1353,(R (R Z5183 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2030,(R (R Z5784 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6848 u4 4),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4216 u79 79),Z7673,(R u12 Z575 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5313 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2211,Z6074,Z2211,Z2211⟩,⟨Z2998,Z6993,Z2998,Z2998⟩⟩,⟨⟨Z980,Z4470,Z980,Z980⟩,⟨(R u80 Z1646 80),Z5436,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7150,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7364,(R u65 Z115 65)⟩,⟨Z1198,Z4687,Z1198,Z1198⟩,⟨Z1867,Z5658,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R Z6769 u4 4),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3852,Z7567,(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1385,(R (R Z5227 u79 79) u103 103),Z1385,Z1385⟩,⟨Z2083,(R Z5830 u103 103),Z2083,Z2083⟩,⟨Z2779,(R Z6872 u4 4),Z2779,Z2779⟩⟩,⟨⟨(R Z694 u16 16),(R Z4274 u84 84),Z7712,(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5349 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨(R u127 Z3038 127),Z7042,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z1015 u4 4),Z4506,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1736,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u45 Z2339 45),Z6510,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3671,Z7491,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5064 u79 79),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1943,(R (R Z5694 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2578 49),(R Z6806 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4126 u84 84),Z7598,(R u12 Z472 12)⟩,⟨Z1407,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1407,Z1407⟩,⟨Z2156,(R (R Z5858 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z6909,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4338 u103 103),Z7743,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R Z5375 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2257 12),Z6238,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3063 64),Z7087,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1120,Z4546,Z1120,Z1120⟩,⟨Z1786,(R Z5534 u103 103),Z1786,Z1786⟩,⟨(R u45 Z2395 45),Z6606,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,Z7235,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,Z7318,(R u65 Z30 65)⟩,⟨Z1147,Z4611,Z1147,Z1147⟩,⟨Z1826,Z5578,Z1826,Z1826⟩,⟨(R u49 Z2496 49),(R Z6728 u4 4),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3724,Z7514,Z290⟩,⟨Z1336,(R (R Z5134 u56 56) u120 120),Z1336,Z1336⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R Z2650 u56 56),(R Z6832 u4 4),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u12 Z522 12),Z4179,Z7652,(R u12 Z522 12)⟩,⟨(R u12 Z1429 12),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2184,(R Z6018 u4 4),Z2184,Z2184⟩,⟨Z2986,Z6959,Z2986,Z2986⟩⟩,⟨⟨(R Z931 u84 84),Z4422,Z7825,(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6371,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3099 u128 128),Z7118,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7346,(R u65 Z67 65)⟩,⟨Z1180,(R (R Z4660 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1855,(R Z5630 u103 103),Z1855,Z1855⟩,⟨(R u113 Z2517 113),(R Z6753 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z317,Z3765,Z7539,Z317⟩,⟨Z1357,(R (R Z5197 u79 79) u84 84),Z1357,Z1357⟩,⟨(R u8 Z2037 8),(R Z5794 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2714 113),(R Z6853 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4230 u79 79),Z7690,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1470 29),(R Z5321 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2219,Z6102,Z2219,Z2219⟩,⟨(R Z3021 u63 63),Z7009,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4483 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3254 127),Z7161,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7371,(R u65 Z125 65)⟩,⟨Z1203,(R (R Z4710 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1871,(R (R Z5668 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2551 113),(R Z6773 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z3857,Z7571,(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1391,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1391,Z1391⟩,⟨(R u109 Z2115 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2783 u120 120),Z6885,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4296 u84 84),Z7718,(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨Z3049,Z7056,Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4523 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,(R (R Z5495 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z7208,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3679,Z7495,(R u65 Z227 65)⟩,⟨Z1278,(R Z5075 u84 84),Z1278,Z1278⟩,⟨Z1951,Z5700,Z1951,Z1951⟩,⟨(R u49 Z2589 49),(R Z6811 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z4138,Z7606,Z492⟩,⟨Z1411,(R (R Z5260 u79 79) u103 103),Z1411,Z1411⟩,⟨Z2160,(R (R Z5869 u56 56) u120 120),Z2160,Z2160⟩,⟨(R Z2942 u125 125),Z6920,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4354 u56 56) u120 120),Z7761,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R Z5380 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u12 Z2262 12),Z6254,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3067,Z7091,Z3067,Z3067⟩⟩,⟨⟨Z1127,(R Z4558 u103 103),Z1127,Z1127⟩,⟨Z1791,(R (R Z5547 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6634,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3436,Z7250,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7285,(R u65 Z19 65)⟩,⟨Z1134,(R (R Z4574 u56 56) u120 120),Z1134,Z1134⟩,⟨(R Z1812 u103 103),(R Z5561 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2457 u16 16),(R Z6713 u4 4),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z247,Z3689,Z7502,Z247⟩,⟨(R u93 Z1293 93),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,(R (R Z5721 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2604 113),(R Z6818 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z4151,Z7633,Z505⟩,⟨(R u12 Z1416 12),(R (R Z5277 u79 79) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2170,(R Z5974 u4 4),Z2170,Z2170⟩,⟨Z2965,Z6946,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4378,Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2273,Z6274,Z2273,Z2273⟩,⟨Z3072,Z7099,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7332,(R u1 Z40 1)⟩,⟨Z1155,(R Z4631 u103 103),Z1155,Z1155⟩,⟨(R Z1840 u4 4),Z5587,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2506 113),(R Z6736 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3737,Z7522,(R Z295 u72 72)⟩,⟨Z1344,(R (R Z5153 u56 56) u120 120),Z1344,Z1344⟩,⟨Z1995,(R (R Z5770 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2662,(R Z6837 u4 4),Z2662,Z2662⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4202 u79 79),Z7661,(R (R Z560 u76 76) u79 79)⟩,⟨Z1443,(R Z5300 u79 79),Z1443,Z1443⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z2991,Z6982,Z2991,Z2991⟩⟩,⟨⟨Z941,Z4444,Z7846,Z941⟩,⟨Z1606,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2307 45),Z6402,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3104 u128 128),Z7125,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7353,Z88⟩,⟨Z1187,Z4667,Z1187,Z1187⟩,⟨Z1860,Z5644,Z1860,Z1860⟩,⟨(R u49 Z2523 49),(R Z6758 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3800,Z7547,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1368,(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),Z1368,Z1368⟩,⟨(R u8 Z2048 8),(R (R Z5811 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2734,(R Z6861 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4240 u56 56) u79 79) u120 120),Z7700,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5335 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,Z6122,Z2229,Z2229⟩,⟨(R u127 Z3030 127),Z7022,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z994,Z4492,Z994,Z994⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5466,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2332 45),Z6474,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7178,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7378,(R u65 Z130 65)⟩,⟨(R u8 Z1213 8),(R (R Z4716 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1920 u103 103),(R Z5682 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6795 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3877,Z7579,(R u65 Z446 65)⟩,⟨Z1396,(R Z5244 u79 79),Z1396,Z1396⟩,⟨Z2136,(R (R Z5847 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u127 Z2828 127),Z6893,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z722,(R Z4307 u84 84),Z7730,Z722⟩,⟨(R u29 Z1502 29),(R Z5364 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2248,Z6194,Z2248,Z2248⟩,⟨Z3056,Z7063,Z3056,Z3056⟩⟩,⟨⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1759,(R (R Z5517 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u109 Z2364 109),Z6554,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7309,(R u65 Z23 65)⟩,⟨Z1138,(R Z4591 u103 103),Z1138,Z1138⟩,⟨(R Z1817 u103 103),Z5566,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u80 Z2476 80),(R Z6718 u4 4),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u8 Z261 8),Z3708,Z7506,(R u8 Z261 8)⟩,⟨Z1322,(R (R Z5098 u56 56) u120 120),Z1322,Z1322⟩,⟨Z1967,(R (R Z5739 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2614 113),(R Z6822 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4159 u103 103),Z7637,(R Z509 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5283 u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2176,(R Z5990 u4 4),Z2176,Z2176⟩,⟨Z2975,Z6950,Z2975,Z2975⟩⟩,⟨⟨Z905,(R Z4392 u103 103),Z7800,Z905⟩,⟨(R u29 Z1554 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2280,Z6350,Z2280,Z2280⟩,⟨Z3086,Z7108,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7336,(R u1 Z44 1)⟩,⟨Z1169,(R Z4639 u103 103),Z1169,Z1169⟩,⟨Z1848,(R (R Z5604 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2510 113),(R Z6742 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3758,Z7526,(R Z299 u72 72)⟩,⟨Z1348,(R (R Z5174 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2001,(R (R Z5779 u56 56) u120 120),Z2001,Z2001⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6842 u4 4),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4211 u79 79),Z7668,(R Z564 u79 79)⟩,⟨(R Z1461 u84 84),(R (R (R Z5307 u56 56) u79 79) u120 120),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2199,Z6062,Z2199,Z2199⟩,⟨Z2995,Z6986,Z2995,Z2995⟩⟩,⟨⟨Z960,Z4458,Z960,Z960⟩,⟨(R u80 Z1638 80),(R (R Z5427 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7145,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,Z7357,(R u1 Z102 1)⟩,⟨Z1195,(R (R Z4680 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1864,Z5654,Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R Z6766 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3842,Z7554,(R u8 Z357 8)⟩,⟨Z1381,(R Z5219 u79 79),Z1381,Z1381⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5825 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2770,(R Z6867 u4 4),Z2770,Z2770⟩⟩,⟨⟨Z671,(R Z4254 u84 84),Z7706,Z671⟩,⟨(R u93 Z1485 93),(R Z5345 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z3034,Z7037,Z3034,Z3034⟩⟩,⟨⟨Z1002,(R (R Z4499 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1733,(R (R Z5477 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u45 Z2336 45),Z6494,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3283 64),Z7185,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3651,Z7390,(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5058 u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1936,Z5688,Z1936,Z1936⟩,⟨Z2575,(R Z6801 u4 4),Z2575,Z2575⟩⟩,⟨⟨Z459,Z3935,Z7585,Z459⟩,⟨Z1403,(R (R Z5250 u79 79) u103 103),Z1403,Z1403⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u49 Z2895 49),Z6905,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4330,Z7739,(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2253,Z6210,Z2253,Z2253⟩,⟨Z3060,Z7084,Z3060,Z3060⟩⟩,⟨⟨Z1111,(R (R Z4540 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u45 Z2384 45),Z6578,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3393,Z7231,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7313,(R u65 Z27 65)⟩,⟨Z1144,(R (R Z4606 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R u49 Z2491 49),(R Z6724 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z281,Z3716,Z7510,Z281⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨Z1972,(R Z5753 u103 103),Z1972,Z1972⟩,⟨Z2628,(R Z6829 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z513 12),Z4167,Z7645,(R u12 Z513 12)⟩,⟨(R u12 Z1425 12),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2180,(R Z6006 u4 4),Z2180,Z2180⟩,⟨Z2983,Z6955,Z2983,Z2983⟩⟩,⟨⟨Z926,(R (R Z4407 u56 56) u120 120),Z7820,Z926⟩,⟨(R u29 Z1565 29),(R Z5400 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2292 u76 76),Z6366,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3093,Z7112,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,Z7343,(R u65 Z64 65)⟩,⟨Z1177,Z4651,Z1177,Z1177⟩,⟨Z1852,(R Z5625 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2514 113),(R Z6750 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3762,Z7534,(R u8 Z309 8)⟩,⟨Z1354,(R (R Z5187 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2032,(R Z5791 u103 103),Z2032,Z2032⟩,⟨Z2681,(R Z6849 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4222 u79 79) u103 103),Z7680,(R u12 Z581 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5316 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨Z2999,Z6994,Z2999,Z2999⟩⟩,⟨⟨(R Z983 u84 84),Z4471,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z5439 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7152,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7365,(R u65 Z116 65)⟩,⟨Z1199,(R (R Z4694 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1868,(R (R Z5659 u56 56) u120 120),Z1868,Z1868⟩,⟨(R u49 Z2532 49),(R Z6770 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z3854,Z7568,(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1388,(R Z5228 u79 79),Z1388,Z1388⟩,⟨(R u45 Z2084 45),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z6874 u4 4),Z2780,Z2780⟩⟩,⟨⟨(R Z695 u16 16),(R Z4276 u84 84),Z7713,(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5350 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨(R u127 Z3042 127),Z7046,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z1042,Z4507,Z1042,Z1042⟩,⟨Z1737,(R Z5485 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7205,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,Z7492,(R u1 Z195 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z5069 u56 56) u79 79) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1945,Z5695,Z1945,Z1945⟩,⟨(R u49 Z2579 49),(R Z6807 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4130,Z7599,(R u12 Z475 12)⟩,⟨Z1408,(R Z5255 u79 79),Z1408,Z1408⟩,⟨Z2157,Z5860,Z2157,Z2157⟩,⟨(R u113 Z2933 113),Z6910,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4340 u103 103),Z7748,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1510 29),(R Z5377 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u12 Z2258 12),Z6242,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u64 Z3064 64),Z7088,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1122,Z4547,Z1122,Z1122⟩,⟨Z1787,(R (R Z5538 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u45 Z2397 45),Z6610,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3432,Z7245,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,Z7320,(R u65 Z31 65)⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨(R u49 Z2497 49),(R Z6731 u4 4),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z291,Z3726,Z7515,Z291⟩,⟨Z1337,(R (R Z5144 u56 56) u120 120),Z1337,Z1337⟩,⟨Z1976,(R Z5761 u103 103),Z1976,Z1976⟩,⟨(R Z2651 u56 56),(R Z6833 u4 4),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z531,Z4183,Z7653,Z531⟩,⟨(R u12 Z1430 12),(R Z5295 u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2185,(R Z6022 u4 4),Z2185,Z2185⟩,⟨Z2987,Z6971,Z2987,Z2987⟩⟩,⟨⟨(R Z932 u84 84),Z4426,Z7830,(R Z932 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2298 45),Z6374,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3100 u128 128),Z7119,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7347,(R u65 Z68 65)⟩,⟨Z1181,Z4662,Z1181,Z1181⟩,⟨Z1856,(R (R Z5634 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z6754 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3793,Z7540,Z320⟩,⟨Z1358,(R (R Z5199 u79 79) u84 84),Z1358,Z1358⟩,⟨(R u8 Z2039 8),(R (R Z5798 u56 56) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2719 113),(R Z6856 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),(R Z4231 u79 79),Z7692,(R u12 (R Z589 u4 4) 12)⟩,⟨(R u29 Z1472 29),(R Z5322 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2220,Z6106,Z2220,Z2220⟩,⟨Z3023,Z7010,Z3023,Z3023⟩⟩,⟨⟨Z988,Z4486,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6458,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7165,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7372,(R u65 Z126 65)⟩,⟨(R u8 Z1204 8),(R (R Z4711 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z1873 45),Z5675,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2552 113),(R Z6774 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7572,(R u1 Z408 1)⟩,⟨Z1392,(R Z5232 u79 79),Z1392,Z1392⟩,⟨(R u109 Z2116 109),Z5840,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2784 u120 120),Z6887,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4298 u56 56) u84 84) u120 120),Z7720,(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),(R Z5356 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2244,Z6178,Z2244,Z2244⟩,⟨Z3052,Z7057,Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1077 93),Z4526,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,(R (R Z5499 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u109 Z2360 109),Z6538,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z7209,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3680,Z7496,(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z5077 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1953,(R (R Z5702 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u49 Z2590 49),(R Z6812 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z495,Z4142,Z7612,Z495⟩,⟨Z1412,(R (R (R Z5264 u56 56) u79 79) u120 120),Z1412,Z1412⟩,⟨Z2161,(R Z5954 u4 4),Z2161,Z2161⟩,⟨Z2946,Z6921,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4355 u56 56) u120 120),Z7769,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2263,Z6258,Z2263,Z2263⟩,⟨Z3068,Z7092,Z3068,Z3068⟩⟩,⟨⟨Z1128,(R Z4559 u103 103),Z1128,Z1128⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,⟨Z3439,Z7251,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38165 ok38165)
